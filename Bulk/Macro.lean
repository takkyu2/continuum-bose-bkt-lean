module

public import Bulk.LocalRequirement
public import Bulk.TurnPair
public import Bulk.Clipped

/-! # Simultaneous stiffness, condensation and macroscopic cycles in three dimensions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk



open MeasureTheory Classical
open scoped ENNReal
open BoseGas2D.Gas (orbit)

/-- The three conclusions concern one and the same canonical ensemble. -/
theorem simultaneous_near (w : Space → ℝ≥0∞) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (hb : ∀ x, w x ≤ 1) (hr : ∀ x, 1 < ‖x‖ → w x = 0)
    (Θ : ℝ) (hc : Local.near w Θ) :
    ∃ ρ₀ a d c : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (1/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        0 < (partitionFunction v L T (n+1) 0).re ∧ a ≤ superfluidFraction v L T (n+1) ∧
        (∀ x y, (densityMatrix v L T n x y).im = 0 ∧ d * ρ ≤ (densityMatrix v L T n x y).re ∧
          (densityMatrix v L T n x y).re ≤ (n+1:ℝ)/L^3) ∧
        d/2 * (n+1:ℝ) ≤ spatialMoment v L T n 0 ∧ spatialMoment v L T n 0 ≤ (n+1:ℝ) ∧
        c^2/2 ≤ pairProbability v L T n ∧
        c ≤ tagMean v L T n (fun k => if c*(n+1) ≤ (k:ℝ) then 1 else 0) ∧
        c ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, c*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) := by
  letI : Profile := ⟨w,hw,he,hb,hr⟩
  obtain ⟨ρ₁,a,d,h₁,ha,hd,H⟩ := Soft.condensed Θ hc
  obtain ⟨ρ₂,t,h₂,ht,K⟩ := Turn.extensive Θ hc
  let c := t/2
  have hc0 : 0 < c := half_pos ht
  refine ⟨max ρ₁ ρ₂,a,d,c,le_max_of_le_left h₁,ha,hd,hc0,fun ρ hρ T hT => ?_⟩
  obtain ⟨hρ₁,hρ₂⟩ := max_le_iff.mp hρ
  obtain ⟨L₁,hL₁,h⟩ := H ρ hρ₁ T hT
  obtain ⟨L₂,_,h'⟩ := K ρ hρ₂ T hT
  refine ⟨max L₁ (max L₂ (max 4 (4/c))),lt_max_of_lt_left hL₁,fun n L hL hn hn' => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨hL1,hL2,h4,hs⟩ := hL
  have hL0 : 0 < L := by linarith
  have hv := Soft.repulsive (one_pos.trans_le (h₁.trans hρ₁))
  obtain ⟨hz,hf,hγ,h0,hN⟩ := h n L hL1 hn hn'
  have ht' := h' n L hL2 hn hn'
  have htag := Turn.tag_from_long hv hL0 hT.1 hc0
    (n := n) (by rw [show 2*c = t by unfold c;ring];exact ht')
  obtain ⟨hp,hsize⟩ := Turn.many (h₁.trans hρ₁) hc0 h4 hs hn
  exact ⟨hz,hf,hγ,h0,hN,Turn.pair_from_tag hv hL0 hT.1 hc0 hp hsize htag,htag,
    Turn.event_from_tag hv hL0 hT.1 htag⟩

theorem simultaneous (w : Space → ℝ≥0∞) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (hb : ∀ x, w x ≤ 1) (hc : ∀ r : ℝ, 0 < r → 0 < volume {x : Space | ‖x‖ < r ∧ 0 < w x})
    (hr : ∀ x, 1 < ‖x‖ → w x = 0)
    (Θ : ℝ) :
    ∃ ρ₀ a d c : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (1/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        0 < (partitionFunction v L T (n+1) 0).re ∧ a ≤ superfluidFraction v L T (n+1) ∧
        (∀ x y, (densityMatrix v L T n x y).im = 0 ∧ d * ρ ≤ (densityMatrix v L T n x y).re ∧
          (densityMatrix v L T n x y).re ≤ (n+1:ℝ)/L^3) ∧
        d/2 * (n+1:ℝ) ≤ spatialMoment v L T n 0 ∧ spatialMoment v L T n 0 ≤ (n+1:ℝ) ∧
        c^2/2 ≤ pairProbability v L T n ∧
        c ≤ tagMean v L T n (fun k => if c*(n+1) ≤ (k:ℝ) then 1 else 0) ∧
        c ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, c*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) :=
  simultaneous_near w hw he hb hr Θ (Local.at_origin hc Θ)

theorem clipped_simultaneous (Θ : ℝ) :
    ∃ ρ₀ a d c : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := clippedCore ρ
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        0 < (partitionFunction v L T (n+1) 0).re ∧ a ≤ superfluidFraction v L T (n+1) ∧
        (∀ x y, (densityMatrix v L T n x y).im = 0 ∧ d * ρ ≤ (densityMatrix v L T n x y).re ∧
          (densityMatrix v L T n x y).re ≤ (n+1:ℝ)/L^3) ∧
        d/2 * (n+1:ℝ) ≤ spatialMoment v L T n 0 ∧ spatialMoment v L T n 0 ≤ (n+1:ℝ) ∧
        c^2/2 ≤ pairProbability v L T n ∧
        c ≤ tagMean v L T n (fun k => if c*(n+1) ≤ (k:ℝ) then 1 else 0) ∧
        c ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, c*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) :=
  simultaneous clipped clipped_measurable clipped_even clipped_small (Local.of_core clipped_core) clipped_range Θ

end Bulk
