module

public import Gas.GaugeProfile

/-! # An amplitude valid for every separation between a fixed pair of boxes -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Gauge

variable {v : ℝ → ℝ≥0∞} {L T G θ ρ D S F u : ℝ} {f : Plane → ℝ} {k m n : ℕ}

theorem pair [NeZero k] (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hu : 0 ≤ u) (hs : L/k ≤ S) (hρ : 0 < ρ) (hD : 0 < D) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hG0 : 0 < G) (hG : θ * G ≤ 1) (c d : Fin 2 → ZMod k)
    (hf : ContDiff ℝ 3 f) (hp : ∀ x w, f (x + period L w) = f x)
    (hF : 1/30*Real.log (1+boxDist c d)-30*(1/30) ≤ F)
    (hfc : ∀ x, boxOf L k x = c → f x = F) (hfd : ∀ x, boxOf L k x = d → f x = 0)
    (hc : fieldTrace v L T m (n+1) (fun X => (∑ i, ‖fderiv ℝ f (X i)‖ ^ 2) +
      u * boxCount L k {c,d} X) ≤ Real.exp (G * (1+(1/30)^2*Real.log (1+boxDist c d))) *
        fieldTrace v L T m (n+1) 0)
    (hm : ∀ᶠ p : ℕ in atTop, ∀ a, gridMean v L T m (fun w : Legs (n+1) (2^(p+1)-1) =>
      ENNReal.ofReal ((boxCount L k {a} (fun i => w i 0) : ℝ)^2)) ≤ ENNReal.ofReal (D*ρ^2)) :
    ∀ᶠ p : ℕ in atTop, ∀ (z : Plane) (R : Set Plane), MeasurableSet R → 1 ≤ 4*volume R →
      (∀ x ∈ R, x ∈ cell L ∧ boxOf L k x = c ∧ boxOf L k (x+z) = d) →
      gridOpen v L T m (2^(p+1)-1) n 0 z ≤
      ENNReal.ofReal (((16*D+32) * Real.exp 2 * (1+2*S)) * ρ * (1+torusNorm L z)^(-(θ/120))) *
        gridPart v L T m (2^(p+1)-1) (n+1) := by
  let b := θ^2 * (G * (1+(1/30)^2*Real.log (1+boxDist c d)))
  have ht := Real.log_nonneg (show (1:ℝ) ≤ 1+boxDist c d by simp)
  have hb : 0 ≤ b := by unfold b; positivity
  have hθf : ContDiff ℝ 3 (θ • f) := contDiff_const.smul hf
  have hθp : ∀ x w, (θ • f) (x+period L w) = (θ • f) x := by simp [hp]
  have hor := eventual_trace hv hL hT hθf hθp hb
    (scale_field hv.measurable hL hT hf hp {c,d} hu hθ.le hθ1 hc)
  let g := (θ/2) • f
  have hg : ContDiff ℝ 3 g := contDiff_const.smul hf
  have hgp : ∀ x w, g (x+period L w) = g x := by simp [g,hp]
  have he : ∀ x, (θ • f) x = 2*g x := by
    intro x
    simp only [g,Pi.smul_apply,smul_eq_mul]
    ring
  filter_upwards [eventual_small T m (n+1),hm,hor] with p hsmall hμ hB
  intro z R hR hV hbox
  have hr : ∀ x ∈ R, x ∈ cell L ∧ boxOf L k x = c ∧ boxOf L k (x+z) = d ∧
      g x - g (x+z) = θ/2*F := by
    intro x hx
    obtain ⟨hl,h1,h2⟩ := hbox x hx
    exact ⟨hl,h1,h2,by simp [g,hfc x h1,hfd (x+z) h2]⟩
  have h := control hv hL hT m n p hθf.continuous.measurable hg.continuous.measurable he hgp
    c d z R hR hr (q := ENNReal.ofReal ρ) ENNReal.ofReal_ne_top hsmall hμ hB
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero (show volume R ≠ 0 by
    intro hh
    simp [hh] at hV)
  obtain ⟨_,h1,h2⟩ := hbox x hx
  refine (cancel hρ hD hb hV h).trans ?_
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (decay hL hs hρ hD hθ hθ1 hG x z c d h1 h2 hF)) _

end BoseGas2D.Gas.Gauge
