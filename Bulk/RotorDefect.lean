module

public import Bulk.RotorConnect

/-! # The trace cost of inserting a further time segment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical BoseGas2D.Gas.Block BoseGas2D.Gas.Cut
open scoped ENNReal

variable {z : Space} {u v J r s t : ℕ} {f : ℝ → ℝ}
    {G E : Type} [Group G] [Countable G] [MeasurableSpace E]
    {act : G → E → E} {ω : G → ℝ} {μ ν : Measure E} {c : ℝ≥0∞}
    {K M R H Q D V : E → E → ℝ≥0∞} {P Y : ℕ → E → E → ℝ≥0∞}

lemma defect (ν : Measure E) {δ : ℝ}
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hfin : pair ν K M ≠ ∞) (hE : ENNReal.ofReal (1-δ) * pair ν K M ≤ pair ν H M)
    (hle : ∀ A B, H A B + D A B = K A B) :
    pair ν D M ≤ ENNReal.ofReal δ * pair ν K M := by
  have hm := sub_nonneg.mpr hd1
  rw [← ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=1-δ)) hfin),
    ← add_mul,← ENNReal.ofReal_add hm hd,sub_add_cancel,ENNReal.ofReal_one]
  exact (add_le_add hE le_rfl).trans
    (pair_le ν ENNReal.one_ne_top fun A B => by rw [hle,one_mul])

lemma pay_step [SFinite ν] (hc : c ≠ 0) (hc' : c ≠ ∞)
    (hp : ∀ i, Measurable (Function.uncurry (P i)))
    (hm : ∀ i k, 1 ≤ i → 1 ≤ k → ∀ A B, c * P (i+k) A B = conv ν (P i) (P k) A B)
    (hH : Measurable (Function.uncurry H)) (hV : Measurable (Function.uncurry V))
    (hle : ∀ A B, V A B ≤ P s A B)
    (hb : ∀ A B, P r A B ≤ 1 * H A B + D A B)
    (he : ∀ A B, c * Q A B = conv ν H V A B)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hJ : r+s < J) :
    pair ν V (P (J-s)) ≤ pair ν Q (P (J-(r+s))) + pair ν D (P (J-r)) := by
  let l := J - (r+s)
  have hl : 1 ≤ l := by dsimp [l];omega
  have h1 : c * pair ν D (P (J-r)) = pair ν D (conv ν (P s) (P l)) := by
    rw [show J-r=s+l by dsimp [l];omega,pair_scale ν hc' (hm s l hs hl)]
  have h2 : c * pair ν V (P (J-s)) = pair ν (P r) (conv ν V (P l)) := by
    rw [show J-s=l+r by dsimp [l];omega,pair_scale ν hc' (hm l r hl hr),
      ← pair_slide ν hV (hp l) (hp r),pair_comm ν (measurable_conv ν hV (hp l)) (hp r)]
  rw [← ENNReal.mul_le_mul_iff_right hc hc',mul_add,h1,h2,pair_scale_left ν hc' he,
    pair_slide ν hH hV (hp l)]
  simpa only [one_mul] using pair_split ν hH (measurable_conv ν hV (hp l))
    ENNReal.one_ne_top hb (H:=conv ν (P s) (P l))
    (fun A B => lintegral_mono fun Y => mul_le_mul_left (hle A Y) (P l Y B))

end Bulk.Roll
