module

public import Bulk.WindLoss
public import Bulk.DilateBounds

/-! # Comparison of the angular characteristic function with two Gaussians -/

public section
open scoped ENNReal
open MeasureTheory Set

namespace Bulk.Winding
open Bulk.Cube Bulk.Vector

variable {v : Space → ℝ≥0∞} {ρ L T a : ℝ} {n : ℕ}

lemma angle_sq (z : Coord) : ‖angle z‖^2 = size z := by
  simp [angle,third,size,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]

lemma phi_lower (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hn : (n:ℝ) ≤ 2*ρ*L^3) :
    bell (2*(ρ*L/T)) ≤ᵐ[cube] phi v L T n := by
  refine .of_forall fun z => ?_
  have h := (gaussian_bounds hv hL hT n (angle z) 1).1
  rw [one_pow,mul_one] at h
  rw [phi,le_div_iff₀ (Tag.partition_pos hv hL hT _)]
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Tag.partition_pos hv hL hT n).le) h
  rw [← angle_sq,neg_mul]
  refine neg_le_neg ?_
  have hh : (n:ℝ) / L^2 ≤ 2 * ρ * L := (div_le_iff₀ (by positivity)).mpr (by linarith)
  calc _ = ((n:ℝ)/L^2) * (1/T * ‖angle z‖^2) := by ring
    _ ≤ 2*ρ*L * (1/T * ‖angle z‖^2) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

lemma phi_upper (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : ∀ (z : Space) (θ : ℝ), (∀ i, |θ*z i| ≤ Real.pi) →
          a*ρ*L*‖z‖^2*θ^2 ≤ -T*Real.log ((twistedZ v L T n z θ).re /
            (partitionFunction v L T n 0).re)) :
    phi v L T n ≤ᵐ[cube] bell (a*(ρ*L/T)) := by
  filter_upwards [cube_mem] with z hz
  have hh := h (angle z) 1 (by
    intro i; fin_cases i
    · simpa [angle] using hz.1.1
    · simpa [angle] using hz.1.2
    simpa [angle,third] using hz.2)
  rw [angle_sq,one_pow,mul_one] at hh
  have hp := div_pos (all_angles hv hL hT n (angle z) 1).1 (Tag.partition_pos hv hL hT n)
  rw [phi,bell,← Real.log_le_log_iff hp (Real.exp_pos _),Real.log_exp]
  rw [show -(a*(ρ*L/T))*size z = -(a*ρ*L*size z)/T by ring]
  exact (le_div_iff₀ hT).mpr (by linarith)

lemma tail_sq (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T) (hn0 : 0 < n) (hn : (n:ℝ) ≤ 2*ρ*L^3)
    (w : Fin 3 → ℤ) :
    radiusSq w / (8 * (ρ*L/T)) ≤ radiusSq w * T * L^2 / (4*n) := by
  have hw : 0 ≤ radiusSq w := by unfold radiusSq; positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ radiusSq w * (4 * (2*ρ*L^3)) := by gcongr
    _ = _ := by field_simp; ring

end Bulk.Winding
