module

public import Mathlib.Data.Nat.Choose.Central
public import Bulk.ShiftShare

/-! # A square-root lower bound for the central binomial mass -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {m n k j : ℕ}

def coin (n j : ℕ) : ℝ := (n.choose j : ℝ) / 2^n

lemma coin_nn (n k : ℕ) : 0 ≤ coin n k := by unfold coin;positivity

def peak (m : ℕ) := coin (2*m) m

lemma peak_step (m : ℕ) :
    2*(m+1:ℝ)*peak (m+1) = (2*m+1:ℝ)*peak m := by
  have hm : (m+1:ℝ)*((m+1).centralBinom:ℝ) = 2*(2*m+1:ℝ)*(m.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold Nat.centralBinom at hm
  rw [Nat.mul_add,Nat.mul_one] at hm
  unfold peak coin
  rw [Nat.mul_add,Nat.mul_one,pow_add]
  field_simp
  linarith only [hm]

lemma peak_sq (m : ℕ) : 1 ≤ (4*m+1:ℝ)*(peak m)^2 := by
  induction m with
  | zero => norm_num [peak,coin]
  | succ m ih =>
    have he : (2*(m+1:ℝ))^2 * ((4*(m+1)+1:ℝ)*peak (m+1)^2) =
        (2*(m+1:ℝ))^2 * ((4*m+1:ℝ)*peak m^2) + peak m^2 := by
      calc
        _ = (4*(m+1)+1:ℝ)*(2*(m+1:ℝ)*peak (m+1))^2 := by ring
        _ = _ := by rw [peak_step];ring
    push_cast
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*(m+1:ℝ))^2)
    rw [he]
    exact (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

lemma peak_ge (hm : 1 ≤ m) : 1/(3*Real.sqrt m) ≤ coin (2*m) m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  apply (sq_le_sq₀ zero_le_one (mul_nonneg (coin_nn _ _) (by positivity))).mp
  rw [one_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  exact (peak_sq m).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end Bulk.RelayShift
