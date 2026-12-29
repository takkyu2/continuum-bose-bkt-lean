module

public import Gas.ModeLoss
public import Gas.Rigidity

/-! # Comparison of the angular characteristic function with two Gaussians -/

public section
open MeasureTheory Set

namespace BoseGas2D.Gas.Disk
open BoseGas2D.Gas.Fourier

variable {ρ L T a : ℝ} {n : ℕ}

lemma angle_sq (z : ℝ × ℝ) : ‖angle z‖^2 = size z := by
  simp [angle,size,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

lemma phi_lower (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (hn : (n:ℝ) ≤ 2*ρ*L^2) :
    bell (2*(ρ/T)) ≤ᵐ[square] phi ρ L T n := by
  refine .of_forall fun z => ?_
  have h := (gaussian_bounds hρ hL hT n (angle z) 1).1
  rw [one_pow,mul_one] at h
  rw [phi,le_div_iff₀ (partition_pos hρ hL hT _)]
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (partition_pos hρ hL hT n).le) h
  rw [← angle_sq,neg_mul]
  refine neg_le_neg ?_
  have hh : (n:ℝ) / L^2 ≤ 2 * ρ := (div_le_iff₀ (by positivity)).mpr hn
  calc _ = ((n:ℝ)/L^2) * (1/T * ‖angle z‖^2) := by ring
    _ ≤ 2*ρ * (1/T * ‖angle z‖^2) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

lemma phi_upper (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    (h : ∀ (z : Plane) (θ : ℝ), (∀ i, |θ*z i| ≤ Real.pi) →
          a*ρ*‖z‖^2*θ^2 ≤ -T*Real.log ((twistedZ ρ L T n z θ).re /
            (partitionFunction (disk ρ) L T n 0).re)) :
    phi ρ L T n ≤ᵐ[square] bell (a*(ρ/T)) := by
  filter_upwards [square_mem] with z hz
  have hh := h (angle z) 1 (by
    intro i; fin_cases i
    · simpa [angle] using hz.1
    simpa [angle] using hz.2)
  rw [angle_sq,one_pow,mul_one] at hh
  have hp := div_pos (all_angles hρ hL hT n (angle z) 1).1 (partition_pos hρ hL hT n)
  rw [phi,bell,← Real.log_le_log_iff hp (Real.exp_pos _),Real.log_exp]
  rw [show -(a*(ρ/T))*size z = -(a*ρ*size z)/T by ring]
  exact (le_div_iff₀ hT).mpr (by linarith)

lemma tail_sq (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T) (hn0 : 0 < n) (hn : (n:ℝ) ≤ 2*ρ*L^2)
    (w : Fin 2 → ℤ) :
    radiusSq w / (8 * (ρ/T)) ≤ radiusSq w * T * L^2 / (4*n) := by
  have hw : 0 ≤ radiusSq w := by unfold radiusSq; positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ radiusSq w * (4 * (2*ρ*L^2)) := by gcongr
    _ = _ := by field_simp; ring

end BoseGas2D.Gas.Disk
