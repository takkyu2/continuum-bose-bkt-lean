module

public import Gas.Schur
public import BoseGas2D.Gas.ConstantOrbital
import BoseGas2D.Gas.GridUpper
import BoseGas2D.Gas.LimitLower
import BoseGas2D.Gas.LoopBoundsHeat

/-!
# Algebraic upper bound at all temperatures and uniform absence of BEC

The orbital is arbitrary, can depend on the state and volume, and is
normalized in L² of a fundamental square. We bound even the integral of
the absolute value of its one-body integrand.
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace BoseGas2D.Gas.Disk

open LoopBounds

theorem any_upper {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ C ν L₀ : ℝ, 0 < C ∧ 0 < ν ∧ 0 < L₀ ∧
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
        ∀ x y : Plane, ‖densityMatrix (disk ρ) L T n x y‖ ≤ C * (1 + torusNorm L (y - x)) ^ (-ν) := by
  obtain ⟨C, ν, L₀, hC, hν, hL₀, H⟩ := any_grid_upper hρ hT
  refine ⟨C, ν, L₀, hC, hν, hL₀, fun n L hL hn x y => ?_⟩
  have hL0 := hL₀.trans_le hL
  have hv := repulsive (one_pos.trans_le hρ)
  have hz : 0 ≤ torusNorm L (y - x) := Real.iInf_nonneg fun u => norm_nonneg _
  obtain ⟨hi, hr, hu⟩ := densityMatrix_le_of_dyadic hv hL0 hT n x y
    (B := C * (1 + torusNorm L (y - x)) ^ (-ν)) (by positivity) (partition_pos hρ hL0 hT _)
    fun m hm => by
      obtain ⟨p₀, hp⟩ := H L m n hL hm hn
      exact ⟨p₀, fun p hp' => by simpa only [add_sub_cancel] using hp p hp' x (y - x)⟩
  have h : densityMatrix (disk ρ) L T n x y = ((densityMatrix (disk ρ) L T n x y).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hi)
  rw [h, Complex.norm_real, Real.norm_of_nonneg hr]
  exact hu

theorem area_bound {L C ν : ℝ} (hL : 1 ≤ L) (hC : 0 < C) (hν : 0 < ν) :
    C * (1 + √L) ^ (-ν) * L ^ 2 + C * (4 * Real.pi * (√L) ^ 2 * Real.exp (1 / 4)) ≤
      (C + C * (4 * Real.pi * Real.exp (1 / 4))) * L ^ (2 - min 1 (ν / 2)) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hv : (1 + √L) ^ (-ν) ≤ L ^ (-(ν / 2)) := by
    rw [show -(ν / 2) = 1 / 2 * (-ν) by ring, Real.rpow_mul hL0.le, ← Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hL0) (by linarith) (by linarith)
  have hp : L ^ (2 - ν / 2) ≤ L ^ (2 - min 1 (ν / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith [min_le_right (1 : ℝ) (ν / 2)])
  have h1 : L ≤ L ^ (2 - min 1 (ν / 2)) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
      (show 1 ≤ 2 - min 1 (ν / 2) by linarith [min_le_left (1 : ℝ) (ν / 2)])
  rw [add_mul, Real.sq_sqrt hL0.le]
  refine add_le_add ?_ ?_
  · calc _ ≤ C * L ^ (-(ν / 2)) * L ^ 2 := by gcongr
      _ = C * L ^ (2 - ν / 2) := by
        rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_two]
        ring
      _ ≤ _ := by gcongr
  · calc _ = C * (4 * Real.pi * Real.exp (1 / 4)) * L := by ring
      _ ≤ _ := by gcongr

theorem orbital_bound {L C ν : ℝ} (hL : 1 ≤ L) (hC : 0 < C) (hν : 0 < ν)
    {γ : Plane → Plane → ℂ}
    (hγ : ∀ x y, ‖γ x y‖ ≤ C * (1 + torusNorm L (y - x)) ^ (-ν))
    {ψ : Plane → ℂ} (hm : Measurable ψ)
    (h1 : ∫⁻ x in cell L, ENNReal.ofReal (‖ψ x‖ ^ 2) = 1) :
    ∫⁻ x in cell L, ∫⁻ y in cell L, ENNReal.ofReal ‖conj (ψ x) * γ x y * ψ y‖ ≤
      ENNReal.ofReal ((C + C * (4 * Real.pi * Real.exp (1 / 4))) * L ^ (2 - min 1 (ν / 2))) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hR : 0 < √L := Real.sqrt_pos.mpr hL0
  let A := C * (4 * Real.pi * (√L) ^ 2 * Real.exp (1 / 4))
  let a := C * (1 + √L) ^ (-ν)
  have hA : 0 < A := by unfold A; positivity
  have ha : 0 < a := by unfold a; positivity
  let p := fun x y => ENNReal.ofReal a + ENNReal.ofReal A * pheat L ((√L) ^ 2) (y - x)
  have hp : Measurable (Function.uncurry p) := measurable_const.add
    (measurable_const.mul ((measurable_pheat _ _).comp (measurable_snd.sub measurable_fst)))
  have hs : ∀ x y, p x y = p y x := fun x y => by unfold p; rw [pheat_sub_comm]
  refine schur_weight hp hs (fun x => ?_) hm h1 fun x y =>
    (ENNReal.ofReal_le_ofReal (hγ x y)).trans (ConstantOrbital.rpow_le hL0 hC hν hR _)
  unfold p
  rw [lintegral_add_left measurable_const, setLIntegral_const, volume_cell hL0,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ConstantOrbital.lintegral_pheat hL0 (by positivity),
    mul_one, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_add (by positivity) hA.le]
  exact ENNReal.ofReal_le_ofReal (area_bound hL hC hν)

/-- All normalized orbitals have subextensive occupation, uniformly over boxes. -/
theorem no_bec {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ D α L₀ : ℝ, 0 < D ∧ 0 < α ∧ 1 ≤ L₀ ∧
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
      ∀ ψ : Plane → ℂ, Measurable ψ → (∫⁻ x in cell L, ENNReal.ofReal (‖ψ x‖ ^ 2)) = 1 →
        (∫⁻ x in cell L, ∫⁻ y in cell L,
          ENNReal.ofReal ‖conj (ψ x) * densityMatrix (disk ρ) L T n x y * ψ y‖ ≤
            ENNReal.ofReal (D * L ^ (2 - α))) ∧
        ‖∫ x in cell L, ∫ y in cell L, conj (ψ x) * densityMatrix (disk ρ) L T n x y * ψ y‖ ≤
          D * L ^ (2 - α) := by
  obtain ⟨C, ν, L₀, hC, hν, _, H⟩ := any_upper hρ hT
  refine ⟨C + C * (4 * Real.pi * Real.exp (1 / 4)), min 1 (ν / 2), max 1 L₀,
    by positivity, by positivity, le_max_left _ _, fun n L hL hn ψ hm h1 => ?_⟩
  obtain ⟨hL1, hL₀⟩ := max_le_iff.mp hL
  have h := orbital_bound hL1 hC hν (H n L hL₀ hn) hm h1
  have hL0 : 0 < L := one_pos.trans_le hL1
  exact ⟨h, norm_double _ (by positivity) h⟩

end BoseGas2D.Gas.Disk
