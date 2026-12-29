module

public import Gas.Gram

/-! # The real exponential transform of the total winding -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Disk

open Limit Cut Analytic

variable {ρ L t T : ℝ} {n : ℕ}

def wt (ρ L t : ℝ) (g : Move n) : ℝ := wTrace ρ L t g.perm g.shift

theorem wt_pos (ρ L : ℝ) (ht : 0 < t) (g : Move n) : 0 ≤ wt ρ L t g :=
  shiftTrace_nonneg (isDominated_planeKernel (measurable_disk ρ) L ht) _

theorem int_boosted (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (z : Plane) :
    (∑' g : Move n, ENNReal.ofReal (wt ρ L t g * Real.exp (L * projected z g.shift))) =
      ENNReal.ofReal (Real.exp (n * t * ‖z‖ ^ 2)) * translated ρ L t n (drift z t) := by
  have := isFiniteMeasure_cellVol hL n
  have hK := isDominated_planeKernel (ι := Fin n) (measurable_disk ρ) L ht
  have hm (g : Move n) : Measurable fun X => lifted ρ L t X (move L g X) :=
    ((isFrame_closed hL n g.perm).measurable_kernel hK L g.shift).ennreal_ofReal
  rw [translated, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [← boosted_eq hρ L ht, boosted]
  rw [lintegral_tsum fun g => ((hm g).mul_const _).aemeasurable]
  refine tsum_congr fun g => ?_
  rw [lintegral_mul_const _ (hm g), ENNReal.ofReal_mul (wt_pos ρ L ht g)]
  refine congrArg (· * _) ?_
  exact ofReal_integral_eq_lintegral_ofReal
    ((isFrame_closed hL n g.perm).integrable_kernel hK ht L g.shift)
    (.of_forall fun X => hK.nonneg _ _)

theorem exp_moment (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (z : Plane) :
    Summable (fun g : Move n => wt ρ L t g * Real.exp (L * projected z g.shift)) ∧
    ∑' g : Move n, wt ρ L t g * Real.exp (L * projected z g.shift) =
      Real.exp (n * t * ‖z‖ ^ 2) * (translated ρ L t n (drift z t)).toReal := by
  have h := int_boosted hρ hL ht n z
  have hn (g : Move n) := mul_nonneg (wt_pos ρ L ht g) (Real.exp_pos (L * projected z g.shift)).le
  have hs := ENNReal.summable_toReal
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (trans_fin hρ hL ht _ _)) h.le)
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at he
  simpa only [ENNReal.toReal_ofReal (hn _)] using And.intro hs he

theorem scaled (z : Plane) (hL : 0 < L) (u : Fin n → Fin 2 → ℤ) (r : ℝ) :
    L * projected (r • ((L⁻¹ : ℝ) • z)) u = r * projected z u := by
  simp only [projected, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

theorem total_moment (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (z : Plane) (r : ℝ) :
    Summable (fun g : Move n => wt ρ L t g * Real.exp (r * projected z g.shift)) ∧
    ∑' g : Move n, wt ρ L t g * Real.exp (r * projected z g.shift) =
      Real.exp (n * t * ‖z‖ ^ 2 / L ^ 2 * r ^ 2) *
        (translated ρ L t n (drift (r • (L⁻¹ • z)) t)).toReal := by
  have h := exp_moment hρ hL ht n (r • (L⁻¹ • z))
  simp only [scaled z hL, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  convert h using 4
  field_simp

theorem compensated_positive (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (z : Plane) :
    Positive (fun r => Real.exp (-(n * t * ‖z‖ ^ 2 / L ^ 2) * r ^ 2) *
      ∑' g : Move n, wt ρ L t g * Real.exp (r * projected z g.shift)) := by
  intro ι _ a x
  simp_rw [(total_moment hρ hL ht n z _).2, ← mul_assoc, ← Real.exp_add,
    neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  exact trans_pos hρ hL ht n (L⁻¹ • z) a x

end BoseGas2D.Gas.Disk
