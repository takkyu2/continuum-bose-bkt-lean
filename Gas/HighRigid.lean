module

public import Gas.HighAxis
public import Gas.Band

/-! # Logarithmically growing cap uniform in density and temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Disk

open MeasureTheory Fourier

theorem high_rigid (Θ : ℝ) :
    ∃ ρ₀ a L₀ : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < L₀ ∧
    ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L^2 →
      ∀ (z : Plane) (θ : ℝ), (∀ i, |θ * z i| ≤ Real.pi) →
        min (T * Real.log ((n+1:ℝ)^2)) (a * ρ * ‖z‖ ^ 2 * θ ^ 2) ≤
          -T * Real.log ((twistedZ ρ L T (n+1) z θ).re /
            (partitionFunction (disk ρ) L T (n+1) 0).re) := by
  letI : ThermalWindow := ⟨Θ⟩
  obtain ⟨ρ₀,ξ,L₀,hρ₀,hξ,hL₀,h⟩ := Phase.high_axis
  have hπ := Real.pi_pos
  refine ⟨ρ₀,ξ/(8*Real.pi^2),L₀,hρ₀,by positivity,hL₀,
    fun ρ hρ' T ht n L hl hn hn' z θ hz => ?_⟩
  have hρ1 := hρ₀.trans hρ'
  have hρ := one_pos.trans_le hρ1
  have hT := ht.1
  obtain ⟨w,hw,hw',he⟩ := choose_axis z θ hz
  have hL := hL₀.trans_le hl
  have hp := partition_pos hρ1 hL hT (n+1)
  have he' := h ρ hρ' T (low_of_le hT ht.2) L n hl hn hn' w hw
  rw [← he] at he'
  have hx := Real.log_le_log (div_pos (all_angles hρ1 hL hT (n+1) z θ).1 hp)
    ((div_le_iff₀ hp).mpr he')
  rw [Real.log_exp] at hx
  refine le_trans ?_ (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hT.le))
  rw [neg_mul_neg,mul_min_of_nonneg _ _ hT.le]
  refine min_le_min le_rfl ?_
  calc _ = ξ * ρ / (8*Real.pi^2) * (‖z‖^2*θ^2) := by ring
    _ ≤ ξ * ρ / (8*Real.pi^2) * (8 * Real.pi ^ 2 * (w 0)^2) :=
      mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = _ := by field_simp

lemma high_phi {ρ L T a : ℝ} {n : ℕ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    (h : ∀ (z : Plane) (θ : ℝ), (∀ i, |θ*z i| ≤ Real.pi) →
        min (T * Real.log ((n+1:ℝ)^2)) (a*ρ*‖z‖^2*θ^2) ≤
          -T*Real.log ((twistedZ ρ L T (n+1) z θ).re /
            (partitionFunction (disk ρ) L T (n+1) 0).re)) :
    ∀ᵐ z ∂square, phi ρ L T (n+1) z ≤ bell (a*(ρ/T)) z + ((n+1:ℝ)^2)⁻¹ := by
  filter_upwards [square_mem] with z hz
  have hh := h (angle z) 1 (by
    intro i; fin_cases i
    · simpa [angle] using hz.1
    simpa [angle] using hz.2)
  rw [angle_sq,one_pow,mul_one] at hh
  have hp := div_pos (all_angles hρ hL hT (n+1) (angle z) 1).1 (partition_pos hρ hL hT (n+1))
  unfold phi bell
  rcases min_le_iff.mp hh with h|h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← Real.log_le_log_iff hp (by positivity),Real.log_inv]
    exact le_of_mul_le_mul_left (by linarith) hT
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← Real.log_le_log_iff hp (Real.exp_pos _),Real.log_exp]
    rw [show -(a*(ρ/T))*size z = -(a*ρ*size z)/T by ring]
    exact (le_div_iff₀ hT).mpr (by linarith)

end BoseGas2D.Gas.Disk
