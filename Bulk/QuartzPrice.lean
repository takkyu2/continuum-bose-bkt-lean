module

public import Bulk.QuartzGap

/-! # Payment for shortages under the unrestricted measure only -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quartz
open MeasureTheory Set Classical Block Route Survive Turn Turn.Beacon Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}
open Cut Limit
open scoped Nat


lemma lift_two (L : ℝ) (a f g : Place n → Place n → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hf : Measurable fun z : Place n × Place n => f z.1 z.2)
    (h : ∀ x y, a x y*c ≤ f x y + g x y*c) :
    (∫⁻ x, ∫⁻ y, a x y ∂volume ∂cellVol L n)*c ≤
      (∫⁻ x, ∫⁻ y, f x y ∂volume ∂cellVol L n) +
      (∫⁻ x, ∫⁻ y, g x y ∂volume ∂cellVol L n)*c := by
  have hm : Measurable fun x => ∫⁻ y, f x y := hf.lintegral_prod_right'
  exact lift_gap (cellVol L n) hc hm fun x =>
    lift_gap volume hc (f:=f x) (hf.comp measurable_prodMk_left) (h x)

variable [NeZero X.N] {W : Mix n j} {E : Event}

set_option maxHeartbeats 370000 in
lemma price (hv : IsRepulsive X.v)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))
    (h : Good X H j) (ha : 0 ≤ X.α) (hb : X.α ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hT : 0 < T) (hj : 2*(j+1) ≤ J) (hh : X.h = 1/T/((J:ℝ)+1)) (δ : ℝ) :
    (∑ π, ptrace E X W T J π ∅) * ENNReal.ofReal (Iris.face X.α δ n) ≤
      (∑ π, total E X W T J π .count) + (n ! : ℝ≥0∞) * gridPart X.v X.L T X.m J n *
      gridMean X.v X.L T X.m (Iris.lost X q δ hj (n:=n)) * ENNReal.ofReal (Iris.face X.α δ n) := by
  have hN : 0 < X.N := NeZero.pos _
  have hL : 0 < X.L := by unfold Par.L;have := h.side;positivity
  have h₂ := gridMean_eq_arms hv hL hT X.m n J j hj (Iris.low X q δ) (Iris.low_meas hv.measurable q δ)
  rw [← hh] at h₂
  change _ = ∫⁻ A, ∫⁻ B, restWeight X.v X.L T X.m J (j+1) B A *
    armsMean X.v X.L X.h X.m j A B (fun P Q => Iris.low X q δ P Q B) ∂volume ∂cellVol X.L n at h₂
  rw [flags_total,linked hv.measurable hw E T J (.flags ∅) (flags_one W),
    linked hv.measurable hw E T J .count (cut_count X W)]
  unfold Iris.lost Glow.firsts Glow.seconds Glow.ends
  rw [h₂]
  have hm : Measurable fun u : Place n × Place n =>
      links E X j T J u.1 u.2 * cutSum X W u.1 u.2 1 .count :=
    (links_meas E hv.measurable j T J).mul (cut_meas hv.measurable hw 1 .count)
  exact lift_two X.L
    (fun A B => links E X j T J A B * cutSum X W A B 1 (.flags ∅))
    (fun A B => links E X j T J A B * cutSum X W A B 1 .count)
    (fun A B => restWeight X.v X.L T X.m J (j+1) B A *
      armsMean X.v X.L X.h X.m j A B (fun P Q => Iris.low X q δ P Q B))
    (ENNReal.ofReal (Iris.face X.α δ n)) ENNReal.ofReal_ne_top hm
    (per_cut hv.measurable hw h ha hb hq hq' E T J δ)

end Bulk.Quartz
