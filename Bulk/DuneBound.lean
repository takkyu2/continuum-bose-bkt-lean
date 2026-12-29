module

public import Bulk.DuneApply

/-! # Selection of the thermal window for the local lower bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ b d₀ θ δ u B : ℝ, 1 ≤ b ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < δ ∧ 0 < u ∧ 0 < B ∧
      ∀ d T : ℝ, 0 < d → d ≤ d₀ → b*d ≤ T → (√T)^3 ≤ θ*d →
        ∀ᶠ L : ℝ in atTop, ∀ N : ℕ, d*L^3/2 ≤ N → (N:ℝ) ≤ 2*d*L^3 →
          Result v L T d δ u B N := by
  obtain ⟨d₀,A,δ,hd₀,hA,hδ,hz⟩ := slabs hv hi
  obtain ⟨b,H,D,hb,hH,hD,hu⟩ := controls hv hi hA
  obtain ⟨R,_,hr⟩ := hv.finite_range
  obtain ⟨C,u,ε,Λ,θ,c⟩ := prepare hi hδ hD (max H R) A
  have hw := width_pos c.span.one
  have hθ := c.small
  have hb' := zero_lt_one.trans_le hb
  refine ⟨b,min d₀ (1/b),θ^2,δ,u,4*width Λ,hb,by positivity,by positivity,hδ,c.goal,by positivity,?_⟩
  intro d T hd hd' ht hc
  have hdt := (le_mul_of_one_le_left hd.le hb).trans ht
  have hT := hd.trans_le hdt
  have hcrit := low_crit c hd hc
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  have hbd : b*d ≤ 1 := by rw [mul_comm];exact (le_div_iff₀ hb').mp hd₂
  have hd₃ := (le_mul_of_one_le_left hd.le hb).trans hbd
  obtain ⟨q,s,w⟩ := choose_size hd hdt c.span.one
  obtain ⟨i,e⟩ := choose_length hd hd₃ hT hθ c.one hc
  filter_upwards [hz d T hd hd₁ hT hcrit,hu d T hd hbd ht (by linarith),room hd (i*q)]
    with L hZ hU hM
  intro N hN hN'
  obtain ⟨hL,hT',hU⟩ := hU
  exact apply_cost hv hi hA hL hT' w e c hd₃ hc
    (fun r hr hs => hU r hr ((le_max_left _ _).trans hs))
    (fun z h => hr z ((le_max_right _ _).trans_lt h)) (hZ N hN hN')
    (hM N hN).1 (hM N hN).2

end Bulk.Dune
