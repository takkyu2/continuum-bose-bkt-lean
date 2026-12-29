module

public import Bulk.FibreObserve
public import Bulk.FibrePrice

/-! # Long-time price with a ratio of the adjacent zero-winding probabilities -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


variable {M : ℝ} {w : Wind}

lemma prob_change (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hM : 0 < M) (hp : windProb v L T n 0 ≤ M * windProb v L T n w) :
    mass L 0 (exactHeat hv hL (one_div_pos.mpr hT) n) ≤
      ENNReal.ofReal M * mass L w (exactHeat hv hL (one_div_pos.mpr hT) n) := by
  rw [mass_eq hv hL hT,mass_eq hv hL hT,← ENNReal.ofReal_mul hM.le,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hp (Tag.partition_pos hv hL hT _).le)

lemma adjacent (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hD : 0 < D)
    (hn' : ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3)
    (hM : 0 < M) (hp : windProb v L T n 0 ≤ M * windProb v L T (n+1) 0) :
    mass L 0 (exactHeat hv hL (one_div_pos.mpr hT) n) ≤
      ENNReal.ofReal (M * insertionCost v (D^3) T 2) *
        mass L 0 (exactHeat hv hL (one_div_pos.mpr hT) (n+1)) := by
  have hc := Bulk.cost_pos (v:=v) (show 0 < D^3 by positivity) hT (show (0:ℝ) < 2 by norm_num)
  rw [mass_eq hv hL hT,mass_eq hv hL hT,← ENNReal.ofReal_mul (mul_pos hM hc).le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul hp (insert_limit hv hL hT (by positivity) hn') (Tag.partition_pos hv hL hT _).le
    (mul_nonneg hM.le (Bulk.Winding.prob_pos hv hL hT _ _))).trans_eq ?_
  ring

lemma loose_ratio (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hD : 0 < D) (hη : 0 < η)
    (h₁ : T ≤ D^2) (h₂ : 1 ≤ D*L) (hn : D^3*L^3/2 ≤ ((n+1:ℕ):ℝ))
    (hn' : ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3)
    (hM : 0 < M) (hp : windProb v L T n 0 ≤ M * windProb v L T (n+1) 0) :
    mass L 0 (loose hv hL (one_div_pos.mpr hT) (1+η) n) ≤
      ENNReal.ofReal (M * (17 * insertionCost v (D^3) T 2)) *
        mass L 0 (exactHeat hv hL (one_div_pos.mpr hT) (n+1)) := by
  apply (ENNReal.mul_le_mul_iff_right (by simp : ((n+1:ℕ):ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top _)).mp
  refine (loose_tr hv hL (one_div_pos.mpr hT) (show 0 < 1+η by positivity) n 0).trans
    ((mul_le_mul' (price_comparison hL hT hD hη h₁ h₂ hn) (adjacent hv hL hT hD hn' hM hp)).trans_eq ?_)
  rw [mul_left_comm M (17:ℝ),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 17)]
  norm_num only [ENNReal.ofReal_ofNat]
  simp only [mul_assoc]

end Bulk.Half.Fibre
