module

public import Bulk.ShiftPeak

/-! # Moderate deviations for the symmetric walk in one coordinate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {m n k j : ℕ}

lemma ratio (m j : ℝ) (h : 0 < m) (hj : 0 ≤ j) (hk : 2*j ≤ m) :
    (m+j+1)*Real.exp (-(2*(2*j+1)/m)) ≤ m-j := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ (m-j)*(2*(2*j+1)/m + 1) := by
      field_simp
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

lemma coin_ratio (hm : 1 ≤ m) (hj : 2*j ≤ m) :
    coin (2*m) (m+j) * Real.exp (-(2*(2*(j:ℝ)+1)/m)) ≤ coin (2*m) (m+(j+1)) := by
  have h : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs : coin (2*m) (m+j+1)*(m+j+1:ℝ) = coin (2*m) (m+j)*(m-j:ℝ) := by
    have e := Nat.choose_succ_right_eq (2*m) (m+j)
    rw [show 2*m-(m+j)=m-j by omega] at e
    have e' := congrArg (Nat.cast (R:=ℝ)) e
    push_cast [Nat.cast_sub (show j ≤ m by omega)] at e'
    unfold coin
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact congrArg (· / (2:ℝ)^(2*m)) e'
  rw [← add_assoc]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m+j+1 by positivity)
  rw [hs,mul_assoc,mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (ratio _ _ h (by positivity) (by exact_mod_cast hj)) (coin_nn _ _)

def localMass (m : ℕ) (x : ℝ) := 1/(3*Real.sqrt m)*Real.exp (-(2*x^2/m))

lemma coin_local (hm : 1 ≤ m) (hj : 2*j ≤ m) :
    localMass m j ≤ coin (2*m) (m+j) := by
  induction j with
  | zero => simpa [localMass] using peak_ge hm
  | succ j ih =>
    have hk : 2*j ≤ m := by omega
    refine le_trans ?_ (coin_ratio hm hk)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih hk) (Real.exp_pos _).le)
    unfold localMass
    rw [mul_assoc,← Real.exp_add]
    push_cast
    apply le_of_eq
    congr 2
    ring

end Bulk.RelayShift
