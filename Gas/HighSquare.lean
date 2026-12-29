module

public import Gas.Orthogonality

/-! # A nonnegative trigonometric polynomial and its integral -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Fourier

open MeasureTheory Finset
variable {ι : Type} [Fintype ι] (d : ι → Fin 2 → ℤ)

def peak (z : ℝ × ℝ) : ℝ :=
  ∑ i, ∑ j, Real.cos (mode (d i-d j) z)

lemma peak_nn (z : ℝ × ℝ) : 0 ≤ peak d z := by
  have h (i j : ι) : mode (d i-d j) z = mode (d i) z - mode (d j) z := by
    simp [mode];ring
  have he : peak d z = (∑ i, Real.cos (mode (d i) z))^2 + (∑ i, Real.sin (mode (d i) z))^2 := by
    simp only [peak,h,Real.cos_sub,sum_add_distrib,sq,sum_mul,mul_sum]
    exact congrArg₂ (· + ·) sum_comm sum_comm
  rw [he]
  positivity

lemma peak_le (z : ℝ × ℝ) : peak d z ≤ (Fintype.card ι:ℝ)^2 := by
  calc _ ≤ ∑ _ : ι, ∑ _ : ι, (1:ℝ) :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => Real.cos_le_one _
    _ = _ := by simp [sq]

lemma peak_int {f : ℝ × ℝ → ℝ} {g : (Fin 2 → ℤ) → ℝ}
    (h : ∀ w, Integrable (fun z => f z * Real.cos (mode w z)) square ∧
      (∫ z, f z * Real.cos (mode w z) ∂square) = g w) :
    Integrable (fun z => f z * peak d z) square ∧
      (∫ z, f z * peak d z ∂square) = ∑ i, ∑ j, g (d i-d j) := by
  have hi (i : ι) : Integrable (fun z => ∑ j, f z * Real.cos (mode (d i-d j) z)) square :=
    integrable_finsetSum _ fun j _ => (h _).1
  simp only [peak,mul_sum]
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h (d i-d j)).1]
  exact sum_congr rfl fun j _ => (h _).2

lemma peak_area (hd : Function.Injective d) :
    Integrable (peak d) square ∧ (∫ z, peak d z ∂square) = Fintype.card ι * area := by
  classical
  have h (w) : Integrable (fun z => (1:ℝ) * Real.cos (mode w z)) square ∧
      (∫ z, 1 * Real.cos (mode w z) ∂square) = if w = 0 then area else 0 := by
    simp only [one_mul]
    exact ⟨Integrable.of_bound (by unfold mode;fun_prop) 1
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _),orth w⟩
  simpa [sub_eq_zero,hd.eq_iff] using peak_int d h

end BoseGas2D.Gas.Fourier
