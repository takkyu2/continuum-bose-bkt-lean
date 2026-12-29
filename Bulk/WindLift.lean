module

public import Bulk.WindSignal
public import Bulk.WindTilt

/-! # Three-dimensional winding modes of the Bose heat kernel -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace Bulk.Winding

open Cut Limit Bulk.Vector Bulk.Cube

variable {v : Space → ℝ≥0∞} {L t : ℝ} {n : ℕ}

def wind (g : Move n) : Fin 3 → ℤ := ∑ i, g.shift i
def angle (z : (ℝ × ℝ) × ℝ) : Space := WithLp.toLp 2 ![z.1.1,z.1.2,z.2]
def radiusSq (w : Fin 3 → ℤ) : ℝ := (w 0 : ℝ)^2 + (w 1 : ℝ)^2 + (w 2 : ℝ)^2

lemma wind_neg (g : Move n) : wind (g⁻¹) = -wind g := by
  simp only [wind,inv_shift,Finset.sum_neg_distrib]
  rw [Equiv.sum_comp g.perm⁻¹ g.shift]

lemma coord (g : Move n) (i : Fin 3) :
    (wind g i : ℝ) = ∑ j, (g.shift j i : ℝ) := by simp [wind,Finset.sum_apply]

lemma wind_projection (g : Move n) (z : (ℝ × ℝ) × ℝ) :
    projected (angle z) g.shift = mode (wind g) z := by
  simp [projected,angle,mode,Fin.sum_univ_three,coord]

lemma wt_reverse (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (g : Move n) :
    wt v L t (g⁻¹) = wt v L t g :=
  wTrace_reverse hv hL ht g.perm g.shift

lemma proj_inv (g : Move n) (z : Space) :
    projected z (g⁻¹).shift = -projected z g.shift := by
  simp only [projected,← coord,wind_neg,Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]

lemma shifted_neg (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (z b : Space) :
    shifted v L t n z (-b) = shifted v L t n z b := by
  rw [shifted,shifted,← (Equiv.inv (Move n)).tsum_eq]
  refine tsum_congr fun g => ?_
  have hb : projected (-b) g.shift = -projected b g.shift := by
    simp [projected,Finset.sum_neg_distrib]
  have h := show off (cm L t n) (-b) z = -off (cm L t n) b z by
    simp only [off,PiLp.neg_apply,mul_neg,Finset.sum_neg_distrib]
  change tiltWt v L t (-b) (g⁻¹) * Real.cos (tiltVar L t (-b) z (g⁻¹)) = _
  rw [tiltWt,tiltWt,tiltVar,tiltVar,wt_reverse hv hL ht,norm_neg,proj_inv,proj_inv,hb,neg_neg,
    h,neg_sub_neg,← neg_sub,Real.cos_neg]

lemma char_signal (v : Space → ℝ≥0∞) (L t : ℝ) (n : ℕ) (z : (ℝ × ℝ) × ℝ) :
    char v L t n (angle z) 1 = signal (wt v L t (n := n)) wind 0 z := by
  simp only [char,signal,one_mul,wind_projection,sub_zero]

theorem signal_eq (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (w : Fin 3 → ℤ) (z : (ℝ × ℝ) × ℝ) :
    signal (wt v L t (n := n)) wind w z =
      char v L t n (angle z) 1 * Real.cos (mode w z) := by
  let p := wt v L t (n := n)
  let f (g : Move n) := p g * Real.cos (mode (wind g - w) z)
  have hs : Summable f := sum_mode (wt_summable hv hL ht n) wind w z
  have hi : Summable (fun g => f g⁻¹) := hs.comp_injective (Equiv.inv (Move n)).injective
  apply (mul_left_cancel₀ (two_ne_zero (α := ℝ)))
  change 2 * (∑' g, f g) = 2 * _
  rw [two_mul]
  have hr : (∑' g, f g) = ∑' g, f g⁻¹ := ((Equiv.inv (Move n)).tsum_eq f).symm
  rw [show (∑' g, f g) + ∑' g, f g = (∑' g, f g) + ∑' g, f g⁻¹ by
    exact congrArg ((∑' g, f g) + ·) hr,← hs.tsum_add hi,char_signal,signal,
    ← tsum_mul_right,← tsum_mul_left]
  refine tsum_congr fun g => ?_
  have he (y u : Fin 3 → ℤ) : mode (y-u) z = mode y z - mode u z := by
    simp only [mode,Pi.sub_apply,Int.cast_sub]; ring
  have hneg (y : Fin 3 → ℤ) : mode (-y) z = -mode y z := by
    simp only [mode,Pi.neg_apply,Int.cast_neg]; ring
  simp only [f,p,wt_reverse hv hL ht,wind_neg,sub_zero,he,hneg,Real.cos_sub,Real.sin_neg,Real.cos_neg]
  ring

end Bulk.Winding
