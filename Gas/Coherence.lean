module

public import Gas.Bundles

/-!
# Coherence and prediction loss under countably many lifts

Keeping the minimizing phase explicit avoids any measurable selection.
The composition inequality below is the triangle inequality after summing
over two choices of lift, without exchanging signed integrals.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Phase

variable {G : Type*} {p q : G → ℝ≥0∞} (x y : G → ℝ)

def amp (p : G → ℝ≥0∞) (x : G → ℝ) : ℂ := ∑' g, ((p g).toReal : ℂ) * wave (x g)

def spent (p : G → ℝ≥0∞) (x : G → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ∑' g, p g * ENNReal.ofReal (loss (x g - a))

def peak (p : G → ℝ≥0∞) (x : G → ℝ) : ℝ≥0∞ := ENNReal.ofReal ‖amp p x‖

theorem abs_amp (hp : ∑' g, p g ≠ ∞) :
    Summable fun g => ‖((p g).toReal : ℂ) * wave (x g)‖ := by
  refine (ENNReal.summable_toReal hp).congr fun g => ?_
  rw [norm_mul,norm_wave,mul_one,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]

theorem spend (hp : ∑' g, p g ≠ ∞) (a : ℝ) :
    spent p x a + peak p x =
      ENNReal.ofReal ((∑' g, (p g).toReal) - (amp p x * wave (-a)).re + ‖amp p x‖) := by
  have hx := (Summable.of_norm (abs_amp x hp)).mul_right (wave (-a))
  have h : Summable fun g => (((p g).toReal : ℂ) * wave (x g) * wave (-a)).re :=
    Summable.of_norm_bounded hx.norm fun g => Complex.abs_re_le_norm _
  have hpos (g : G) : 0 ≤ (p g).toReal - (((p g).toReal : ℂ) * wave (x g) * wave (-a)).re := by
    rw [mul_assoc, ← wave_add, Complex.re_ofReal_mul, ← mul_one (p g).toReal,
      mul_assoc, one_mul, ← mul_sub]
    exact mul_nonneg ENNReal.toReal_nonneg (loss_nonneg _)
  have hs := ENNReal.summable_toReal hp
  rw [amp, ← tsum_mul_right, Complex.re_tsum hx, ← hs.tsum_sub h,
    ENNReal.ofReal_add (tsum_nonneg hpos) (norm_nonneg _), ENNReal.ofReal_tsum_of_nonneg hpos (hs.sub h)]
  refine congrArg (· + peak p x) (tsum_congr fun g => ?_)
  have hf : p g ≠ ∞ := ne_top_of_le_ne_top hp (le_tsum (f := p) g)
  rw [mul_assoc, ← wave_add, Complex.re_ofReal_mul]
  rw [show (p g).toReal - (p g).toReal * (wave (x g + -a)).re =
    (p g).toReal * loss (x g-a) by unfold loss; rw [sub_eq_add_neg (x g) a]; ring,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]

theorem sum_real (hp : ∑' g, p g ≠ ∞) :
    ENNReal.ofReal (∑' g, (p g).toReal) = ∑' g, p g := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) (ENNReal.summable_toReal hp)]
  exact tsum_congr fun g => ENNReal.ofReal_toReal (ne_top_of_le_ne_top hp (le_tsum (f := p) g))

theorem balance (hp : ∑' g, p g ≠ ∞) :
    spent p x (best (amp p x)) + peak p x = ∑' g, p g := by
  rw [spend x hp,best_eq,Complex.ofReal_re,sub_add_cancel,sum_real hp]

theorem cover (hp : ∑' g, p g ≠ ∞) (a : ℝ) :
    ∑' g, p g ≤ spent p x a + peak p x := by
  rw [spend x hp, ← sum_real hp]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := Complex.re_le_norm (amp p x * wave (-a))
  rw [norm_mul,norm_wave,mul_one] at h
  linarith

theorem cover_prod (hp : ∑' g, p g ≠ ∞) (hq : ∑' g, q g ≠ ∞) (a : ℝ) :
    (∑' h, p h) * (∑' k, q k) ≤
      (∑' k, q k * ∑' h, p h * ENNReal.ofReal (loss (x h + y k - a))) + peak p x * peak q y := by
  let w (t : G × G) := q t.1 * p t.2
  let z (t : G × G) := x t.2 + y t.1
  have hw : ∑' t, w t = (∑' h, p h) * ∑' k, q k := by
    unfold w
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
    exact mul_comm _ _
  have he : peak w z = peak p x * peak q y := by
    have h : amp w z = amp q y * amp p x := by
      rw [amp,amp,amp,tsum_mul_tsum_of_summable_norm (abs_amp y hq) (abs_amp x hp)]
      refine tsum_congr fun t => ?_
      unfold w z
      rw [ENNReal.toReal_mul,Complex.ofReal_mul,wave_add]
      ring
    rw [peak,h,norm_mul,ENNReal.ofReal_mul (norm_nonneg _),mul_comm]; rfl
  rw [← hw, ← he]
  refine (cover z (p := w) (by rw [hw]; exact ENNReal.mul_ne_top hp hq) a).trans_eq ?_
  unfold spent
  rw [tsum_prod']
  simp only [w,z,mul_assoc,ENNReal.tsum_mul_left]

end BoseGas2D.Gas.Phase
