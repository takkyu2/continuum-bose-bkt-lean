module

public import Bulk.PruneTable

/-! # Exact exchange symmetry survives the deletion of bare rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Table

open MeasureTheory Set Classical Block Wire Bulk.Prune
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {D : Table ι} (g : D.Gas) {r : ℝ} {t : State ι} {α β : Perm ι}

lemma Gas.cancel (he : ¬D.Allowed t) : g.weight r t = 0 := by
  unfold Allowed at he
  push Not at he
  obtain ⟨i,d,hi,hf⟩ := he
  rw [Gas.weight,marks_eq,Finset.prod_eq_zero
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i,show t.2 i ≠ none by simp [hi]⟩),
    zero_mul,ENNReal.ofReal_zero,mul_zero]
  rw [hi,proposal,allot,ite_eq_right hf]

lemma price_at (he : D.Allowed t) (i : ι) (hi : t.2 i ≠ none) :
    D.proposal r t.1 i (t.2 i) = r := by
  obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp hi
  rw [hd,proposal,allot,ite_eq_left (he _ _ hd)]

lemma Gas.symmetric (r : ℝ) : Symmetric D.cell (g.weight r) := by
  intro t α β hl
  by_cases he : D.Allowed t
  swap
  · rw [g.cancel he,g.cancel (mt (allowed_move hl).mp he)]
  have hb (i) : (move α β t).2 i = none ↔ t.2 i = none := same_off hl.1 i
  have hb1 : Finset.univ.filter (fun i => (move α β t).2 i = none) =
      Finset.univ.filter (fun i => t.2 i = none) := by ext;simp [hb]
  have hb2 : Finset.univ.filter (fun i => (move α β t).2 i ≠ none) =
      Finset.univ.filter (fun i => t.2 i ≠ none) := by ext;simp [hb]
  rw [Gas.weight, Gas.weight, back_move hl he, marks_eq, marks_eq, hb1,hb2]
  refine congrArg (_ * ·) (congrArg ENNReal.ofReal (congrArg₂ (· * ·) ?_ ?_))
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hh := (Finset.mem_filter.mp hi).2
    rw [price_at he _ hh,price_at ((allowed_move hl).mpr he) _ (mt (hb i).mp hh)]
  · refine poly_congr ?_ ?_
    · intro i hi
      have hh : (move α β t).1 i = t.1 i :=
        both_off hl.1 hl.2 (Finset.mem_filter.mp hi).2
      simp [omitCost,proposal,allot,hh]
    · intro S hs
      refine Model.congr _ (fun i hi => g.row _ _ i ?_) (g.common _ _) (fun _ _ => rfl)
      exact (both_off hl.1 hl.2 (Finset.mem_filter.mp (hs hi)).2).symm

variable {g} {b m j M : ℕ} {p : ℝ}

theorem Small.bound [Nonempty ι] (h : Small g r) (hc : Calibrated b m)
    (F : Perm ι → Point → Prop) (hp : 0 ≤ p) (ht : Tail m M r p)
    (hs : ∀ π, ∀ z ∈ region b j, ¬F π z → D.Supply M π z) :
    (∑ π, g.total π) * ENNReal.ofReal (3 * (m:ℝ) * vol b j) ≤
      (∑ π, g.total π * ENNReal.ofReal (longest π)) +
      ∑ U ∈ (region b j).powerset, toll b m j p U *
        ∑ π, (if ∀ z ∈ U, F π z then g.total π else 0) := by
  choose a ha he using h.joint
  have he' : jointMeasure g.total a = g.weight r := funext fun t => he _ _
  refine supply_bound hc F ha (by rw [he'];exact g.symmetric r)
    (by linarith [h.mat.le]) hp ht ?_
  intro π _ z hz hf
  obtain ⟨I,h1,h2,h3⟩ := hs π z hz hf
  refine ⟨I,h1,h2,fun i hi d => ?_⟩
  rw [proposal,allot,ite_eq_left (h3 i hi d)]

end Bulk.Route.Table
