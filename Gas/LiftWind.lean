module

public import Gas.Signal
public import Gas.Shifted

/-! # Two-dimensional winding modes of the Bose heat kernel -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Disk

open Cut Limit BoseGas2D.Gas.Fourier

variable {ρ L t : ℝ} {n : ℕ}

def wind (g : Move n) : Fin 2 → ℤ := ∑ i, g.shift i
def angle (z : ℝ × ℝ) : Plane := WithLp.toLp 2 ![z.1,z.2]
def radiusSq (w : Fin 2 → ℤ) : ℝ := (w 0 : ℝ)^2 + (w 1 : ℝ)^2

lemma wind_neg (g : Move n) : wind (g⁻¹) = -wind g := by
  simp only [wind,inv_shift,Finset.sum_neg_distrib]
  rw [Equiv.sum_comp g.perm⁻¹ g.shift]

lemma coord (g : Move n) (i : Fin 2) :
    (wind g i : ℝ) = ∑ j, (g.shift j i : ℝ) := by simp [wind,Finset.sum_apply]

lemma wind_projection (g : Move n) (z : ℝ × ℝ) :
    projected (angle z) g.shift = mode (wind g) z := by
  simp [projected,angle,mode,Fin.sum_univ_two,coord]

lemma wt_reverse (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (g : Move n) :
    wt ρ L t (g⁻¹) = wt ρ L t g :=
  wTrace_reverse hρ L ht g.perm g.shift

lemma proj_inv (g : Move n) (z : Plane) :
    projected z (g⁻¹).shift = -projected z g.shift := by
  simp only [projected,← coord,wind_neg,Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]

lemma shifted_neg (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (n : ℕ) (z b : Plane) :
    shifted ρ L t n z (-b) = shifted ρ L t n z b := by
  rw [shifted,shifted,← (Equiv.inv (Move n)).tsum_eq]
  refine tsum_congr fun g => ?_
  have hb : projected (-b) g.shift = -projected b g.shift := by
    simp [projected,Finset.sum_neg_distrib]
  have h := show off (cm L t n) (-b) z = -off (cm L t n) b z by
    simp only [off,PiLp.neg_apply,mul_neg,Finset.sum_neg_distrib]
  change tiltWt ρ L t (-b) (g⁻¹) * Real.cos (tiltVar L t (-b) z (g⁻¹)) = _
  rw [tiltWt,tiltWt,tiltVar,tiltVar,wt_reverse hρ L ht,norm_neg,proj_inv,proj_inv,hb,neg_neg,
    h,neg_sub_neg,← neg_sub,Real.cos_neg]

lemma char_signal (ρ L t : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    char ρ L t n (angle z) 1 = signal (wt ρ L t (n := n)) wind 0 z := by
  simp only [char,signal,one_mul,wind_projection,sub_zero]

theorem signal_eq (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (w : Fin 2 → ℤ) (z : ℝ × ℝ) :
    signal (wt ρ L t (n := n)) wind w z =
      char ρ L t n (angle z) 1 * Real.cos (mode w z) := by
  let p := wt ρ L t (n := n)
  let f (g : Move n) := p g * Real.cos (mode (wind g - w) z)
  have hs : Summable f := sum_mode (wt_summable hρ hL ht n) wind w z
  have hi : Summable (fun g => f g⁻¹) := hs.comp_injective (Equiv.inv (Move n)).injective
  apply (mul_left_cancel₀ (two_ne_zero (α := ℝ)))
  change 2 * (∑' g, f g) = 2 * _
  rw [two_mul]
  have hr : (∑' g, f g) = ∑' g, f g⁻¹ := ((Equiv.inv (Move n)).tsum_eq f).symm
  rw [show (∑' g, f g) + ∑' g, f g = (∑' g, f g) + ∑' g, f g⁻¹ by
    exact congrArg ((∑' g, f g) + ·) hr,← hs.tsum_add hi,char_signal,signal,
    ← tsum_mul_right,← tsum_mul_left]
  refine tsum_congr fun g => ?_
  have he (y u : Fin 2 → ℤ) : mode (y-u) z = mode y z - mode u z := by
    simp only [mode,Pi.sub_apply,Int.cast_sub]; ring
  have hneg (y : Fin 2 → ℤ) : mode (-y) z = -mode y z := by
    simp only [mode,Pi.neg_apply,Int.cast_neg]; ring
  simp only [f,p,wt_reverse hρ L ht,wind_neg,sub_zero,he,hneg,Real.cos_sub,Real.sin_neg,Real.cos_neg]
  ring

end BoseGas2D.Gas.Disk
