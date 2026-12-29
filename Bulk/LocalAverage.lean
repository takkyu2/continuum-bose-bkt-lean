module

public import Bulk.LocalFibers

/-! # Integrate the displacements and recover the unshifted energy -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

open FieldBound
variable {v : Space → ℝ≥0∞} {A L : ℝ} {m n : ℕ}
  {f : (Fin n → Space) → ℝ}

lemma spent_meas (hv : Measurable v) (L A : ℝ) (m : ℕ) :
    Measurable (Function.uncurry (spent (n:=n) v L A m)) := by
  unfold Function.uncurry spent
  exact Finset.measurable_fun_sum _ fun i _ => (clip_meas hv L A m i).comp
    (measurable_fst.add ((single_meas i).comp measurable_snd))

lemma spent_abs (v : Space → ℝ≥0∞) (ha : 0 ≤ A) (L : ℝ) (m : ℕ)
    (X : Fin n → Space) (z : Space) :
    |spent v L A m X z| ≤ n * A := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, A := sum_le_sum fun i _ => clip_abs ha i (X+Pi.single i z)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
variable {w : Space → ℝ≥0∞} {r : ℝ}

lemma product (u : Window w r) (hv : Measurable v) (ha : 0 ≤ A)
    (hf : IsNice L f) (hL : 0 < L) (m : ℕ) :
    Integrable (Function.uncurry fun X z => spent v L A m X z * f X ^ 2)
      ((volume.restrict (cells _ L)).prod (volume.restrict u.U)) := by
  have : IsFiniteMeasure (volume.restrict (cells (Fin n) L)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact volume_cells_lt_top hL⟩
  have : IsFiniteMeasure (volume.restrict u.U) :=
    ⟨by rw [Measure.restrict_apply_univ];exact u.fin.lt_top⟩
  obtain ⟨C,hC⟩ := hf.sq.bound hL
  refine Integrable.of_bound
    ((spent_meas hv L A m).mul (hf.sq.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
    (n*A*C : ℝ) (.of_forall fun p => ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (spent_abs _ ha _ _ _ _) (hC _) (abs_nonneg _) (by positivity)

lemma averaged (u : Window w r) (hv : Measurable v) (ha : 0 ≤ A)
    (hf : IsNice L f) (hL : 0 < L) (m : ℕ) (hr : A * r^2 ≤ 1) :
    (∫ X in cells _ L, ∫ z in u.U, spent v L A m X z * f X ^ 2) ≤
      volume.real u.U * (4 * formEnergy L (energy v L m) f) := by
  have hi := product u hv ha hf hL m
  rw [integral_integral_swap hi]
  have hu : IsFiniteMeasure (volume.restrict u.U) :=
    ⟨by rw [Measure.restrict_apply_univ];exact u.fin.lt_top⟩
  refine (setIntegral_mono_on hi.integral_prod_right (integrable_const _) u.meas
    (g:=fun _ => 4 * formEnergy L (energy v L m) f) (fun z hz => ?_)).trans_eq ?_
  · have hs := u.short hz
    rw [Metric.mem_ball,dist_zero_right] at hs
    exact spatial hv ha hf hL m ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hs.le 2) ha).trans hr)
  · rw [setIntegral_const,smul_eq_mul]

end Bulk.Local
