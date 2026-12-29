module

public import Bulk.ShiftMask

/-! # A linear number of trials on any grid of bounded spacing -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {R k m : ℕ} {s F a G L U r : ℝ} {w : Fin 3 → ℤ}

def speed (R : ℕ) (F : ℝ) := 1/(24*R*F)

lemma trial_scale (hR : 1 ≤ R) (hF : 0 < F) (hs : 1 ≤ s) (hsF : s ≤ F)
    (hk : 48*R ≤ k) :
    ∃ m : ℕ, 4 ≤ m ∧ R*(2*m) ≤ k/6 ∧ speed R F * (k*s) ≤ m ∧ (m:ℝ) ≤ k*s := by
  let m := k/(12*R)
  have hr : 0 < 12*R := by omega
  have hm : 4 ≤ m := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hl : 12*R*m ≤ k := Nat.mul_div_le k _
  have hu : k < 12*R*(m+1) := by
    rw [mul_comm]
    exact lt_of_not_ge fun h => (Nat.not_succ_le_self m) ((Nat.le_div_iff_mul_le hr).mpr h)
  have hu' : k ≤ 24*R*m := by
    have : 12*R ≤ 12*R*m := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  have hmr : m ≤ k := (Nat.le_mul_of_pos_left m hr).trans hl
  refine ⟨m,hm,(Nat.le_div_iff_mul_le (by norm_num)).mpr ?_,?_,?_⟩
  · nlinarith
  · have hx : (k:ℝ) ≤ 24*R*m := by exact_mod_cast hu'
    unfold speed
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact (mul_le_mul hx hsF (by linarith) (by positivity)).trans_eq (by ring)
  · exact (show (m:ℝ) ≤ k by exact_mod_cast hmr).trans (le_mul_of_one_le_right (by positivity) hs)

end Bulk.RelayShift
