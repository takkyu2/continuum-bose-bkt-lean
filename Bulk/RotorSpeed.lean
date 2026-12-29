module

public import Bulk.RotorRate
public import Bulk.ShiftScale

/-! # A single positive rate of flips works for every prescribed small loss -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Finset Classical RelayShift

variable {z : Space} {a c : ℝ} {m n : ℕ} {f g : ℝ → ℝ}

theorem rate_for_all :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ,
      ∀ k : ℕ, n₀ ≤ k → ∀ s D : ℝ, 1 ≤ s → s ≤ D →
      ∃ m : ℕ, 4 ≤ m ∧ 1-δ ≤ factor (k/6) (2*m) ∧
        speed R D * (k*s) ≤ m ∧ (m:ℝ) ≤ k*s := by
  obtain ⟨R,hR,h⟩ := precise_rate
  refine ⟨R,hR,fun δ hd => ?_⟩
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1/2:ℝ) < 1)
  refine ⟨max (48*R) (N*(12*R)),fun k hk s D hs hD => ?_⟩
  obtain ⟨hk,hk'⟩ := max_le_iff.mp hk
  let m := k/(12*R)
  have hle := Nat.div_le_self k (12*R)
  have h1 : 0 < 12*R := by omega
  have hm : 4 ≤ m := (Nat.le_div_iff_mul_le h1).mpr (by omega)
  have ha : N ≤ m := (Nat.le_div_iff_mul_le h1).mpr hk'
  have hl : 12*R*m ≤ k := Nat.mul_div_le k _
  have hu : k < 12*R*(m+1) := by
    rw [mul_comm]
    exact lt_of_not_ge fun he => (Nat.not_succ_le_self m) ((Nat.le_div_iff_mul_le h1).mpr he)
  have hu' : k ≤ 24*R*m := by
    have : 12*R ≤ 12*R*m := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  have hv : R*(2*m) ≤ k/6 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
  have hf := pow_le_pow_of_le_one (a := (1/2:ℝ)) (by norm_num) (by norm_num) (show N ≤ 2*m by omega)
  have hF : 0 < D := by linarith
  refine ⟨m,hm,(sub_le_sub_left (hf.trans hN.le) 1).trans (h _ _ hv),?_,?_⟩
  · have hx : (k:ℝ) ≤ 24*R*m := by exact_mod_cast hu'
    unfold speed
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact (mul_le_mul hx hD (by linarith) (by positivity)).trans_eq (by ring)
  exact (show (m:ℝ) ≤ k by exact_mod_cast hle).trans (le_mul_of_one_le_right (by positivity) hs)

end Bulk.Roll
