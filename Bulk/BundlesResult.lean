module

public import Bulk.BundlesThermal
public import Bulk.LobbyThermal
public import Bulk.JunctionCycles

/-! # Simultaneous stiffness, condensation and macroscopic cycles on the thermal scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bundles
open MeasureTheory Filter
open BoseGas2D.Gas (orbit)
open scoped ENNReal

theorem simultaneous {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ d₀ a b η : ℝ, 0 < θ ∧ 0 < d₀ ∧ 0 < a ∧ 0 < b ∧ 0 < η ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → (√T)^3 ≤ θ*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*d*L^3 →
    a/2 ≤ superfluidFraction v L T (n+1) ∧ twistBounds v d L T n a ∧
    b*((n:ℝ)+1) ≤ spatialMoment v L T n 0 ∧ η^2/2 ≤ pairProbability v L T n ∧
    η ≤ tagMean v L T n (fun i => if η*(n+1) ≤ (i:ℝ) then 1 else 0) ∧
    η ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, η*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) := by
  obtain ⟨θ₁,d₁,a,h₁,hd₁,ha,hs⟩ := Bundles.thermal hv hi
  obtain ⟨θ₂,d₂,b,h₂,hd₂,hb,hb'⟩ := Lobby.thermal hv hi
  obtain ⟨θ₃,d₃,η,h₃,hd₃,hη,hc⟩ := Junction.uniform_cycles hv hi
  refine ⟨min θ₁ (min θ₂ θ₃),min d₁ (min d₂ d₃),a,b,η,
    by positivity,by positivity,ha,hb,hη,?_⟩
  intro d T hd hd' hT ht
  have hx := ht.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hd.le)
  have hy := ht.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hd.le)
  have hz := hy.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hd.le)
  have hw := hy.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hd.le)
  obtain ⟨hd₀,hd₄⟩ := le_min_iff.mp hd'
  obtain ⟨hd₅,hd₆⟩ := le_min_iff.mp hd₄
  obtain ⟨L₁,he⟩ := eventually_atTop.1 (hs d T hd hd₀ hT hx)
  obtain ⟨L₂,hL₂,hcond⟩ := hb' d T hd hd₅ hT hz
  obtain ⟨L₃,hL₃,hcycles⟩ := hc d T hd hd₆ hT hw
  refine ⟨max L₁ (max L₂ L₃),by positivity,?_⟩
  intro L n hl hn hn'
  obtain ⟨hl₁,hl₀⟩ := max_le_iff.mp hl
  obtain ⟨hl₂,hl₃⟩ := max_le_iff.mp hl₀
  have h := he L hl₁ n hn hn'
  exact ⟨Gap.fraction_le_of_twist hv (hL₂.trans_le hl₂) hT h,h,
    hcond L n hl₂ hn hn',hcycles L n hl₃ hn hn'⟩

end Bulk.Bundles
