module

public import Gas.GaugeSide

/-! # A two-sided estimate for the tilted open kernel -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Gauge
open RareArms Chessboard

variable {v : ℝ → ℝ≥0∞} {L T F : ℝ} {f g : Plane → ℝ} {k : ℕ}

theorem control (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (m n p : ℕ)
    (hf : Measurable f) (hg : Measurable g) (he : ∀ x, f x = 2*g x)
    (hp : ∀ x u, g (x + period L u) = g x)
    (c d : Fin 2 → ZMod k) (z : Plane) (R : Set Plane) (hR : MeasurableSet R)
    (hr : ∀ x ∈ R, x ∈ cell L ∧ boxOf L k x = c ∧ boxOf L k (x+z) = d ∧ g x - g (x+z) = F)
    {D U q : ℝ≥0∞} (hq : q ≠ ⊤)
    (ht : 1/T/2^(p+1) * (((n+1:ℕ):ℝ)^2*m) ≤ 1/2)
    (hm : ∀ a, gridMean v L T m (fun w : Legs (n+1) (2^(p+1)-1) =>
      ENNReal.ofReal ((boxCount L k {a} (fun i => w i 0) : ℝ)^2)) ≤ D)
    (hu : tiltTrace L (1/T/2^(p+1)) (n+1) (2^p-1) (energy v L m) f ≤ U) :
    q * (volume R * (E F * gridOpen v L T m (2^(p+1)-1) n 0 z)) ≤
      2 * (2 * (D * gridPart v L T m (2^(p+1)-1) (n+1)) + q^2 * U) := by
  let h := 1/T/2^(p+1)
  let B := dyadicPow p (bent hv.measurable L h m (n+1) hf)
  let M := dyadicPow p (bent hv.measurable L h m (n+1) hg)
  have hh : 0 < h := by unfold h; positivity
  have ha := (related_bent hv.measurable L h m (n+1) hg).pow p
  have hd := double_related hv.measurable L h m (n+1) hf he p
  have rev := reverse_grid (L := L) hv.measurable hh p ht
  have hb := (line_le_tilt hv.measurable hL hh m (n+1) p hf).trans hu
  refine le_trans (mul_le_mul_right (endpoints hv hL hT m n p hg hp c d z R hR hr) _) ?_
  rw [mul_add,two_mul]
  refine add_le_add (side hv.measurable hL hT c hq M B ?_ (hm c) hb)
    (side hv.measurable hL hT d hq (star M) (star B) ?_ (hm d) ((back B).trans_le hb))
  · intro X w hw
    rw [square]
    exact marked_moment ha hd (total_perm g) rev X q w hq hw
  intro X w hw
  rw [square]
  exact marked_opposite ha hd (total_perm g) rev X q w hq hw

end BoseGas2D.Gas.Gauge
