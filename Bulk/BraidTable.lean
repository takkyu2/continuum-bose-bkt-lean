module

public import Bulk.BraidSum

/-! # A comparison for the original matching after all direction marks have been integrated out -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Table
open Bulk.Wire Bulk.Prune Bulk.Block Classical MeasureTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j M : ℕ}
  {D : Table ι} {g : D.Gas} {π : Perm ι} {r ε p η K B : ℝ} {d : Way} {i k : ι} {S U : Finset ι}


lemma Fine.total_sum (h : Fine g r η) :
    ∑ t, g.weight r t = ∑ π, g.total π := by
  choose a ha he using h.toSmall.joint
  have he' : jointMeasure g.total a = g.weight r := funext fun t => he _ _
  rw [← he',Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun π _ => joint_row ha _ _

lemma draw_cost {a : (ι → Paint) → ℝ} (X : ι → Point) (w : ι → Paint → ℝ) (F : Point → Prop)
    (hw : RebateLaw w a) (hr : r ≤ 1) (hp : 0 ≤ p) (ht : Tail m M r p)
    (h : ∀ z ∈ region b j, ¬ F z → Ready X w r M z) (u : ℝ≥0∞) :
    ∑ c, u * ENNReal.ofReal (a c) * ENNReal.ofReal (4 * deficit b m j X c) ≤
      ∑ U ∈ (region b j).powerset, toll b 1 j p U * (if ∀ z ∈ U, F z then u else 0) := by
  have hw' := hw.unit
  have h1 := avg_deficit hw' (F := F) (fun _ hT => short_flags hw hr hp ht h hT)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (4:ℝ))
  have h3 : u * ENNReal.ofReal (4 * avg a (deficit b m j X)) ≤
      u * ENNReal.ofReal (4 * ∑ U ∈ (region b j).powerset, price b j p U * mark (∀ z ∈ U,F z)) :=
    mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
  · rw [← avg_left,avg,ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (hw'.nn c)
      (mul_nonneg (by positivity) (deficit_nn _ _ _ _ _))),Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [ENNReal.ofReal_mul (hw'.nn c),mul_assoc]
  · rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
      (fun U _ => mul_nonneg (by positivity) (mul_nonneg (price_nn hp _ _ _) (mark_nn _))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    unfold toll
    rw [Nat.cast_one,mul_one]
    by_cases he : ∀ z ∈ U,F z
    · rw [ite_eq_left he,mark_true he,mul_one,mul_comm]
    · rw [ite_eq_right he,mark_false he];simp

lemma Fine.lost (h : Fine g r η) (F : Perm ι → Point → Prop) (hp : 0 ≤ p)
    (ht : Tail m M r p) (hs : ∀ π, ∀ z ∈ region b j, ¬F π z → D.Supply M π z) :
    (∑ t, g.weight r t * ENNReal.ofReal (4 * Route.deficit b m j D.cell t.2)) ≤
      ∑ U ∈ (region b j).powerset, toll b 1 j p U *
        ∑ π, (if ∀ z ∈ U, F π z then g.total π else 0) := by
  choose a ha he using h.toSmall.joint
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (region b j).powerset)]
  refine Finset.sum_le_sum fun π _ => ?_
  have hh (z) (hz : z ∈ region b j) (hf : ¬F π z) : Ready D.cell (D.proposal r π) r M z := by
    obtain ⟨I,h1,h2,h3⟩ := hs π z hz hf
    refine ⟨I,h1,h2,fun i hi d => ?_⟩
    rw [proposal,allot,ite_eq_left (h3 i hi d)]
  have h' := draw_cost D.cell (D.proposal r π) (F π) (ha π)
    (by linarith [h.mat.le] : r ≤ 1) hp ht hh (g.total π)
  simp only [he] at h'
  exact h'

structure Covered (D : Table ι) (S : Finset ι) (b j : ℕ) (K : ℝ) : Prop where
  inside : ∀ i, D.cell i ∈ region b j
  marked : ∀ π, D.back π ≠ 0 → ∀ i, D.startOK i → i ∈ S
  cap : ∀ π, D.back π ≠ 0 → ∀ z ∈ region b j,
    ((Finset.univ.filter (fun i => D.startOK i ∧ D.cell i = z)).card:ℝ) ≤ K

lemma Covered.loc (hc : Covered D S b j K) {t : State ι} (ht : g.weight r t ≠ 0) (d : Way) :
    Braid.Located b j D.cell t.2 d K := by
  have ha : D.Allowed t := by by_contra hn; exact ht (g.cancel hn)
  have hb : D.back t.1 ≠ 0 := by intro he; exact ht (by simp [Gas.weight,he])
  refine ⟨fun i _ => hc.inside i,fun z hz => le_trans ?_ (hc.cap _ hb z hz)⟩
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨hh,he⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ha i d (Braid.chosen_mem.mp hh)).1,he⟩

end Bulk.Route.Table
