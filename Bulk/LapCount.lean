module

public import Bulk.LapRun
public import Gas.Arc

/-! # How much particle mass is needed to carry a given total winding? -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

open Classical Winding
variable {q : ℝ}

def moving (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) :=
  Finset.univ.filter (fun i => (∑ j ∈ orbit π i, u j) ≠ 0)

lemma slow {π : Perm (Fin n)} {u : Fin n → Fin 3 → ℤ} (h : ¬running L q 0 π u) (i : Fin n) :
    ‖period L (∑ j ∈ orbit π i, u j)‖ ≤ q*(orbit π i).card := by
  simp only [running,smul_zero,sub_zero,not_exists,not_lt] at h
  exact h i

lemma long {π : Perm (Fin n)} {u : Fin n → Fin 3 → ℤ} (hL : 0 < L)
    (h : ¬running L q 0 π u) (i : Fin n) (hi : i ∈ moving π u) :
    L ≤ q*(orbit π i).card :=
  (unit_period hL.le (Finset.mem_filter.mp hi).2).trans (slow h i)

theorem carry {π : Perm (Fin n)} {u : Fin n → Fin 3 → ℤ} (hL : 0 < L)
    (h : ¬running L q 0 π u) (a : Fin 3) :
    L * |((∑ j, u j a : ℤ):ℝ)| ≤ q * (moving π u).card := by
  let f := fun j => (u j a:ℝ)
  rw [Int.cast_sum,← BoseGas2D.Gas.Seam.average_orbit π f]
  have he : q * (moving π u).card =
      ∑ i, if (∑ j ∈ orbit π i, u j) ≠ 0 then q else 0 := by
    rw [← Finset.sum_filter,moving,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hL.le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hc : 0 < ((orbit π i).card:ℝ) := by
    exact_mod_cast (BoseGas2D.Gas.Tag.size π i).1
  rw [abs_div,abs_of_pos hc,← mul_div_assoc,div_le_iff₀ hc]
  have he' : ∑ j ∈ orbit π i, f j = (((∑ j ∈ orbit π i, u j) a):ℝ) := by
    simp [f,Finset.sum_apply]
  rw [he']
  split
  · have hz := abs_apply_le_norm (period L (∑ j ∈ orbit π i, u j)) a
    rw [period_coord,abs_mul,abs_of_pos hL] at hz
    exact hz.trans (slow h i)
  · rename_i h0
    rw [not_not] at h0
    rw [h0]
    simp

lemma every {π : Perm (Fin n)} {u : Fin n → Fin 3 → ℤ} {b : Fin 3 → ℤ}
    (hL : 0 < L) (h : ¬running L q b π u) (hq : q < L) (hb : b ≠ 0) :
    ∀ i, (∑ j ∈ orbit π i, u j) ≠ 0 := by
  intro i hi
  have hl : (orbit π i).card ≠ 0 := Nat.ne_of_gt (BoseGas2D.Gas.Tag.size π i).1
  have hh : (0:ℝ) < (orbit π i).card := by exact_mod_cast Nat.pos_of_ne_zero hl
  apply h
  refine ⟨i,?_⟩
  rw [hi,zero_sub,Unfold.period_neg,norm_neg]
  have he : period L ((orbit π i).card • b) = ((orbit π i).card:ℝ) • period L b := by
    ext a
    simp [period_coord,nsmul_eq_mul]
    ring
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hh,mul_comm]
  exact mul_lt_mul_of_pos_left (hq.trans_le (unit_period hL.le hb)) hh

end Bulk.Lap
