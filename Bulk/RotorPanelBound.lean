module

public import Bulk.RotorPanel

/-! # Uniform bounds and measurability of the coded test -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift
variable {X : Type} {z : Space} {S : Finset Wind} {n : ℕ} {H : ℝ}
variable (P : Panel X z S n H)

namespace Panel

lemma default_cost (t : ℝ) (h : ¬P.active t) (ht : t ≠ 0) : P.cost t = H+2 := by
  rw [cost,dite_eq_right h,ite_eq_right ht]

lemma cost_meas : Measurable P.cost := by
  have hc : (insert 0 {t | P.active t}).Countable := P.active_set.insert 0
  have hd (x : ℝ) (h : x ∉ insert 0 {t | P.active t}) : P.cost x = H+2 :=
    P.default_cost x (fun ha => h (Set.mem_insert_of_mem _ ha))
      (fun hx => h (Set.mem_insert_iff.mpr (Or.inl hx)))
  intro V _
  by_cases h : H+2 ∈ V
  · rw [← compl_compl (P.cost ⁻¹' V)]
    apply MeasurableSet.compl
    apply Set.Countable.measurableSet
    refine hc.mono ?_
    intro x hx
    by_contra hn
    exact hx (show P.cost x ∈ V by rwa [hd _ hn])
  apply Set.Countable.measurableSet
  refine hc.mono ?_
  intro x hx
  by_contra hn
  apply h
  rwa [← hd _ hn]

lemma cost_nn (t : ℝ) : 0 ≤ P.cost t := by
  have := P.pos
  unfold cost readout
  split_ifs <;> positivity

lemma cost_cap (t : ℝ) : P.cost t ≤ H+2 := by
  have := P.pos
  rw [cost]
  split
  next h =>
    have h₁ := P.nn h.choose.1 (P.home h.choose.1 + code z h.choose.2)
    refine (approx_hi n h₁).trans (add_le_add (P.cap _ _) ?_)
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  split <;> linarith

def offset (x : X) := P.home x - P.tag.val (P.index x)

lemma offset_meas [MeasurableSpace X] (hc : Measurable P.home)
    (hp : Measurable (Function.uncurry P.field)) : Measurable P.offset := by
  have hi : Measurable P.index := by
    refine Measurable.of_eval fun w => (measurable_digits n).comp ?_
    exact hp.comp (measurable_id.prodMk (hc.add_const _))
  exact hc.sub ((measurable_of_countable P.tag.val).comp hi)

end Panel

end Bulk.Roll
