module

public import Gas.LiftWind

/-! # A Gaussian bound relative to the zero-winding weight at every temperature -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Disk

open Cut Limit BoseGas2D.Gas.Fourier

variable {ρ L t : ℝ} {n : ℕ}

def bias (R : ℝ) (w : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 ![(w 0:ℝ)/(2*R),(w 1:ℝ)/(2*R)]

lemma centred (hR : 0 < cm L t n) (w : Fin 2 → ℤ) (g : Move n) (z : ℝ × ℝ) :
    tiltVar L t (bias (cm L t n) w) (angle z) g = mode (wind g - w) z := by
  rw [tiltVar,wind_projection]
  simp only [off,mode,Pi.sub_apply,Int.cast_sub,angle,bias,Fin.sum_univ_two,
    WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp
  ring

lemma peak (ρ : ℝ) (hR : 0 < cm L t n) {w : Fin 2 → ℤ} (g : Move n) (hg : wind g = w) :
    tiltWt ρ L t (bias (cm L t n) w) g =
      Real.exp (radiusSq w / (4 * cm L t n)) * wt ρ L t g := by
  rw [tiltWt,mul_comm (wt _ _ _ _),← mul_assoc,← Real.exp_add]
  congr 2
  simp only [projected,← coord,hg,radiusSq,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,
    sq_abs,bias,Fin.sum_univ_two,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp
  ring

lemma peak_atom (ρ : ℝ) (hR : 0 < cm L t n) (w : Fin 2 → ℤ) :
    atom (tiltWt ρ L t (bias (cm L t n) w) (n := n)) wind w =
      Real.exp (radiusSq w / (4 * cm L t n)) * atom (wt ρ L t (n := n)) wind w := by
  rw [atom,atom,← tsum_mul_left]
  exact tsum_congr fun g => by split <;> simp [*,peak ρ hR]

theorem gaussian_atom (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (hn : 0 < n)
    (w : Fin 2 → ℤ) :
    Real.exp (radiusSq w / (4 * cm L t n)) * atom (wt ρ L t (n := n)) wind w ≤
      atom (wt ρ L t (n := n)) wind 0 := by
  have hR : 0 < cm L t n := by unfold cm; positivity
  let b := bias (cm L t n) w
  have h := tiltWt_summable hρ hL ht n b
  have h0 := wt_summable hρ hL ht n
  have he : signal (tiltWt ρ L t b (n := n)) wind w ≤ signal (wt ρ L t (n := n)) wind 0 := by
    intro z
    have hx := compare_shift hρ hL ht n (angle z) b
    rw [shifted_neg hρ L ht,char_signal] at hx
    have h' : signal (tiltWt ρ L t b (n := n)) wind w z = shifted ρ L t n (angle z) b := by
      simp only [signal,shifted,b,centred hR]
    rw [h']
    linarith
  have hi := integral_mono (signal_int h wind w) (signal_int h0 wind 0) he
  rw [inverse h,inverse h0,peak_atom ρ hR] at hi
  exact (mul_le_mul_iff_right₀ area_pos).mp hi

end BoseGas2D.Gas.Disk
