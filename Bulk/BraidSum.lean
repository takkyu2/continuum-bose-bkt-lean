module

public import Bulk.BraidPair

/-! # Pay one entry, or two different entries, before forgetting the directions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Table
open Bulk.Wire Bulk.Prune Bulk.Block Classical MeasureTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j M : ℕ}
  {D : Table ι} {g : D.Gas} {π : Perm ι} {r ε p η K B : ℝ} {d : Way} {i k : ι} {S U : Finset ι}


lemma Fine.represent (h : Fine g r η) (π : Perm ι) (f : (ι → Paint) → ℝ) (hn : ∀ c, 0 ≤ f c) :
    (∑ c, g.weight r (π,c) * ENNReal.ofReal (f c)) =
      D.back π * ENNReal.ofReal (avg (g.rateLaw r π) f) := by
  by_cases hb : D.back π = 0
  · simp [Gas.weight,hb]
  · rw [avg,ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (h.law_nn hb _) (hn c)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [ENNReal.ofReal_mul (h.law_nn hb _),← mul_assoc];rfl

lemma Fine.income (h : Fine g r η) (π : Perm ι) (hs : ∀ i ∈ S, D.Eligible i (π i) d) :
    g.total π * ENNReal.ofReal ((1-η)*r) * S.card ≤
      ∑ c, g.weight r (π,c) * ENNReal.ofReal (Braid.income (D.paid η) d (π,c)) := by
  by_cases hb : D.back π = 0
  · rw [Gas.total,hb]; simp
  rw [h.represent _ _ (fun _ => h.pay.income_nn _ _),Gas.total,mul_assoc,mul_assoc,
    ← mul_assoc (ENNReal.ofReal ((g.lawAt π).Z g.S .univ)),
    ← ENNReal.ofReal_mul ((g.lawAt π).nn _ _),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (mul_nonneg ((g.lawAt π).nn _ _)
      (mul_nonneg (sub_nonneg.mpr h.le) h.pos.le))]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (h.lower_sum hb hs)) _

omit [DecidableEq ι] in
lemma restrict_pairs {t : State ι} (ha : D.Allowed t)
    (hs : ∀ i, D.startOK i → i ∈ S) (u : ι → ι → ℝ) (d : Way) :
    Braid.pairs u d t =
      ∑ i ∈ S, ∑ k ∈ S, Braid.fee u d t i * (Braid.fee u d t k * hit t.1 i k) := by
  have hf (i) (hi : i ∉ S) : Braid.fee u d t i = 0 :=
    ite_eq_right fun he => hi (hs i (ha i d he).1)
  simp only [Braid.pairs,Net.Mosaic.gram,Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ S) (f:=fun i =>
    ∑ k, Braid.fee u d t i * (Braid.fee u d t k * hit t.1 i k))
    (fun i _ hi => by simp [hf i hi])]
  exact Finset.sum_congr rfl fun _ _ =>
    (Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by simp [hf k hk]).symm

lemma Fine.pairs (h : Fine g r η) (π : Perm ι) (d : Way)
    (hs : D.back π ≠ 0 → ∀ i, D.startOK i → i ∈ S) :
    (∑ c, g.weight r (π,c) * ENNReal.ofReal (Braid.pairs (D.paid η) d (π,c))) ≤
      g.total π * ENNReal.ofReal (S.card + r^2 * collisions π S) := by
  by_cases hb : D.back π = 0
  · simp [Gas.weight,hb]
  let F := fun c => ∑ i ∈ S, ∑ k ∈ S, Braid.fee (D.paid η) d (π,c) i *
      (Braid.fee (D.paid η) d (π,c) k * hit π i k)
  have hn (c) : 0 ≤ F c :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (h.pay.fee_nn _ _ _) (mul_nonneg (h.pay.fee_nn _ _ _) (hit_mem _ _ _).1)
  refine le_trans (b := ∑ c, g.weight r (π,c) * ENNReal.ofReal (F c)) ?_ ?_
  · refine Finset.sum_le_sum fun c _ => ?_
    by_cases he : D.Allowed (π,c)
    · rw [restrict_pairs he (hs hb)]
    rw [g.cancel he,zero_mul];exact zero_le
  rw [h.represent _ _ hn,Gas.total,mul_assoc,← ENNReal.ofReal_mul ((g.lawAt π).nn _ _)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (h.subtotal hb _ _)) _

end Bulk.Route.Table
