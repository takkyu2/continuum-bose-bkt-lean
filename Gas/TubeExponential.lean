module

public import Gas.TubeStraight

/-! # Exponential lower bound in distance for the full continuum density matrix -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

namespace Tube
open Disk Bath

variable {n : ℕ} {ρ L T p : ℝ}

theorem geometric (hp : 0 < p) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
    c * Real.exp (-C * r) ≤ p^(⌊r⌋₊+1) := by
  let c := min p (1/2)
  have hc : 0 < c := lt_min hp (by norm_num)
  have hn : Real.log c < 0 := Real.log_neg hc (by unfold c; exact (min_le_right _ _).trans_lt (by norm_num))
  refine ⟨c,-Real.log c,hc,neg_pos.mpr hn,fun r hr => ?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ hc.le (min_le_left p (1/2)) (⌊r⌋₊+1))
  rw [pow_succ',neg_neg]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.floor_le hr) hn.le)
  rw [mul_comm (Real.log c) (⌊r⌋₊:ℝ), Real.exp_nat_mul,Real.exp_log hc] at he
  exact he

lemma fit_length (hρ : 1 ≤ ρ) (hL : 6 ≤ L)
    (hge : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ)) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2*L) :
    ⌊r⌋₊ ≤ n := by
  have h' : (⌊r⌋₊:ℝ) ≤ n := by
    push_cast at hge
    nlinarith [Nat.floor_le hr, mul_le_mul_of_nonneg_right hρ (sq_nonneg L)]
  exact_mod_cast h'

def rate (ρ T : ℝ) := unitMass (1/T) (lineCount (1/T)) * step ρ T

lemma rate_pos (hρ : 0 < ρ) (hT : 0 < T) : 0 < rate ρ T :=
  mul_pos (unitMass_pos (one_div_pos.mpr hT) _) (step_pos hρ hT)

theorem route_kernel (hρ : 1 ≤ ρ) (hL : 6 ≤ L) (hT : 0 < T)
    (hge : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ)) (hle : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2) (x y : Plane) :
    rate ρ T ^ (⌊torusNorm L (y-x)⌋₊+1) ≤ row ρ L T n x y := by
  have hl : 1 ≤ L := by linarith
  have hl' := one_pos.trans_le hl
  have ht := one_div_pos.mpr hT
  obtain ⟨u,hu⟩ := Disk.exists_torusNorm_eq hl' (y-x)
  let z := y-x+period L u
  have hz : ‖z‖ ≤ 2*L := hu.ge.trans (within_side hl' _)
  obtain ⟨C,hC⟩ := straight hl ht hz x
  have hxy : row ρ L T n x (x+z) = row ρ L T n x y := by
    rw [show x+z = y+period L u by unfold z; abel]
    exact (ENNReal.ofReal_eq_ofReal_iff (row_nonneg hρ hl' hT n x _) (row_nonneg hρ hl' hT n x _)).mp
      (row_periodic ρ hl' hT n x u y)
  have hb := unitMass_pos ht (lineCount (1/T))
  rw [hu,← hxy,rate,mul_pow]
  refine estimate hρ hl hT hge hle (fit_length hρ hL hge (norm_nonneg _) hz)
    (pow_nonneg hb.le _) fun j => ?_
  exact route_open ρ hl (by positivity) ht (mul_div_cancel₀ _ (by positivity)) hC

end Tube

theorem Disk.exponential_floor {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (L : ℝ), 6 ≤ L →
      ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 → ∀ x y : Plane,
      c * Real.exp (-C * torusNorm L (y-x)) ≤ (densityMatrix (disk ρ) L T n x y).re := by
  obtain ⟨c,C,hc,hC,h⟩ := Tube.geometric (Tube.rate_pos (one_pos.trans_le hρ) hT)
  refine ⟨c,C,hc,hC,fun n L hL hge hle x y => ?_⟩
  have hl : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ) := by push_cast; linarith
  exact (h _ (Unfold.torusNorm_nonneg L (y-x))).trans
    (Tube.route_kernel hρ hL hT hl (by simpa using hle) x y)

end BoseGas2D.Gas
