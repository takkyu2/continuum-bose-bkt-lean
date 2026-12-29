module

public import Bulk.ArcVacuum

/-! # Summing the two cyclic distances in a fixed row -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Arc
open MeasureTheory Set Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}

def charge (v : Space → ℝ≥0∞) (a b : Fin k) :=
  factor * (vacuum (a-b).val + vacuum (b-a).val) * strength v

lemma charge_nn (v : Space → ℝ≥0∞) (a b : Fin k) : 0 ≤ charge v a b :=
  mul_nonneg (mul_nonneg factor_pos.le (add_nonneg (vac_nn _) (vac_nn _))) (strength_nn v)

lemma charge_swap (v : Space → ℝ≥0∞) (a b : Fin k) : charge v a b = charge v b a := by
  unfold charge
  rw [add_comm]

lemma sub_vals {a b : Fin k} (hab : a < b) :
    (b-a).val = b.val-a.val ∧ (a-b).val = k-(b.val-a.val) := by
  rw [Fin.val_sub,Fin.val_sub]
  rw [show k-a.val+b.val = (b.val-a.val)+k by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : b.val-a.val < k),Nat.mod_eq_of_lt (by omega : k-b.val+a.val < k)]
  omega

lemma total_vac (k : ℕ) : ∑ j : Fin k, vacuum j.val ≤ critical := by
  rw [Fin.sum_univ_eq_sum_range (f:=vacuum)]
  cases k with
  | zero => simpa using critical_pos.le
  | succ k =>
    have hv : vacuum 0 = 0 := by simp [vacuum,Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0)]
    rw [Finset.sum_range_succ',hv,add_zero]
    exact vac_summable.sum_le_tsum _ (fun i _ => vac_nn _)

def rate := factor * (critical+critical)

lemma rate_pos : 0 < rate := mul_pos factor_pos (add_pos critical_pos critical_pos)

lemma row_sum (v : Space → ℝ≥0∞) (a : Fin k) :
    ∑ b, charge v a b ≤ rate * strength v := by
  letI : NeZero k := ⟨by have := a.isLt;omega⟩
  have h₁ : ∑ b : Fin k, vacuum (a-b).val = ∑ b : Fin k, vacuum b.val :=
    Equiv.sum_comp (Equiv.subLeft a) fun z => vacuum z.val
  have h₂ : ∑ b : Fin k, vacuum (b-a).val = ∑ b : Fin k, vacuum b.val :=
    Equiv.sum_comp (Equiv.subRight a) fun z => vacuum z.val
  unfold charge rate
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,h₁,h₂]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (total_vac k) (total_vac k)) factor_pos.le)
    (strength_nn v)

end Bulk.Arc
