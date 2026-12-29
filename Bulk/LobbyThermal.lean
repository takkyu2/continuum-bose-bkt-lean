module

public import Bulk.LobbyBand
public import Bulk.CordThermal

/-! # A uniform condensate fraction at a fixed fraction of the thermal scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lobby
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
open Dial Gauge
variable {P₀ : ℝ} {J₀ : Walk.Risk n j} {W₁ : Finset (Vertex g)}
open BoseGas2D.Gas.Phase (loss rate)
variable {γ : ℝ} {i₀ : Fin 3}
variable {κ₀ : ℝ}
open Foyer
variable {g₀ : ℕ} {d₀ : ℝ}


theorem thermal {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ d₀ η : ℝ, 0 < θ ∧ 0 < d₀ ∧ 0 < η ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T →
    (√T)^3 ≤ θ*d → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
    d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*d*L^3 → η*((n:ℝ)+1) ≤ spatialMoment v L T n 0 := by
  obtain ⟨B,θ,η,d₁,hB,hθ,hη,h₁,h⟩ := band hv hi
  have hb : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨d₂,a,w,u,h₂,_,hw,_,hcold⟩ := Gap.fixed_uniform hv hi (show 0 < 2*B by positivity)
  refine ⟨θ,min (d₁/2) d₂,min (w/2) η,hθ,by positivity,by positivity,?_⟩
  intro d T hd hd' hT ht
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  rcases le_total T (2*B*d) with h₀|h₀
  · obtain ⟨L₀,hL₀,he⟩ := hcold d T hd hd₂ hT h₀
    refine ⟨L₀,hL₀,fun L n hL hn hn' => ?_⟩
    have hc := (he L n hL hn hn').1.2.2.2.1
    norm_num at hc
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)) hc
  have h₃ := h d T hd (by linarith) (by nlinarith) ht
  have h₄ := h (2*d) T (by positivity) (by linarith) (by linarith) (by nlinarith)
  obtain ⟨L₀,hh⟩ := eventually_atTop.1 ((h₃.and h₄).and (eventually_gt_atTop (0:ℝ)))
  refine ⟨L₀,(hh _ le_rfl).2,fun L n hL hn hn' => ?_⟩
  obtain ⟨he,he'⟩ := (hh L hL).1
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)) ?_
  rcases le_total ((n:ℝ)+1) (d*L^3) with hm|hm
  · exact he n hn hm
  exact he' n (by linarith) hn'

end Bulk.Lobby
