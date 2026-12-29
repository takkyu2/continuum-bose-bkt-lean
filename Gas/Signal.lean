module

public import Gas.Orthogonality

/-! # Inverting an absolutely summable real series of winding weights -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real

namespace BoseGas2D.Gas.Fourier

variable {ι : Type} [Countable ι] {p : ι → ℝ}

def atom (p : ι → ℝ) (W : ι → Fin 2 → ℤ) (w : Fin 2 → ℤ) :=
  ∑' i, if W i = w then p i else 0

def signal (p : ι → ℝ) (W : ι → Fin 2 → ℤ) (w : Fin 2 → ℤ) (z : ℝ × ℝ) :=
  ∑' i, p i * Real.cos (mode (W i - w) z)

omit [Countable ι] in
lemma cos_bound (p t : ℝ) : ‖p * Real.cos t‖ ≤ ‖p‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

omit [Countable ι] in
lemma sum_mode (hp : Summable p) (W : ι → Fin 2 → ℤ) (w : Fin 2 → ℤ) (z : ℝ × ℝ) :
    Summable fun i => p i * Real.cos (mode (W i - w) z) :=
  Summable.of_norm_bounded hp.norm fun _ => cos_bound _ _

lemma signal_int (hp : Summable p) (W : ι → Fin 2 → ℤ) (w : Fin 2 → ℤ) :
    Integrable (signal p W w) square := by
  have hm : Measurable (signal p W w) := by
    unfold signal
    exact Measurable.tsum fun i => by unfold mode; fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (∑' i, ‖p i‖) (.of_forall fun z => ?_)
  exact (norm_tsum_le_tsum_norm (sum_mode hp W w z).norm).trans
    ((sum_mode hp W w z).norm.tsum_le_tsum (fun i => cos_bound _ _) hp.norm)

lemma inverse (hp : Summable p) (W : ι → Fin 2 → ℤ) (w : Fin 2 → ℤ) :
    (∫ z, signal p W w z ∂square) = area * atom p W w := by
  let f (i : ι) (z : ℝ × ℝ) := p i * Real.cos (mode (W i - w) z)
  have hi (i : ι) : Integrable (f i) square :=
    Integrable.of_bound (by unfold f mode; fun_prop) ‖p i‖ (.of_forall fun _ => cos_bound _ _)
  have hs : Summable fun i => ∫ z, ‖f i z‖ ∂square := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      (fun i => ?_) (hp.norm.mul_left (square.real univ))
    simpa using integral_mono (hi i).norm (integrable_const (‖p i‖ : ℝ))
      (show (fun z => ‖f i z‖) ≤ fun _ => ‖p i‖ from fun _ => cos_bound _ _)
  rw [show signal p W w = (fun z => ∑' i, f i z) by rfl,
    ← integral_tsum_of_summable_integral_norm hi hs,atom,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  unfold f
  rw [integral_const_mul,orth]
  simp only [sub_eq_zero]
  split <;> simp [mul_comm]

end BoseGas2D.Gas.Fourier
