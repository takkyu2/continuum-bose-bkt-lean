module

public import Bulk.HelicityWindow

/-! # Both response boundaries converge to the ideal transition temperature in ratio -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.NearIdeal
open MeasureTheory
open scoped ENNReal Nat
open Filter Topology
variable {v : Space → ℝ≥0∞} {L T ρ ε Δ d D a c : ℝ} {n N : ℕ}



lemma ratio {F : ℝ → ℝ} (h : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (1-ε)*idealTemperature ρ ≤ F ρ ∧ F ρ ≤ (1+ε)*idealTemperature ρ) :
    Tendsto (fun ρ => F ρ / idealTemperature ρ) (𝓝[>] 0) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := by unfold δ;positivity
  have h₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h₂ : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  filter_upwards [h δ hδ h₁,self_mem_nhdsWithin] with ρ hp hρ
  have ht := ideal_pos (show 0 < ρ from hρ)
  rw [Real.dist_eq,abs_lt]
  have hl := (le_div_iff₀ ht).mpr hp.1
  have hu := (div_le_iff₀ ht).mpr hp.2
  constructor <;>linarith

theorem control {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    (∀ ρ T : ℝ, 0 < ρ → 0 < T → 0 ≤ lowerHelicity v ρ T ∧ lowerHelicity v ρ T ≤ upperHelicity v ρ T ∧
      upperHelicity v ρ T ≤ 2*ρ) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ T : ℝ, 0 < ρ → ρ ≤ ρ₀ → 0 < T →
      (T ≤ (1-ε)*idealTemperature ρ → c*ρ ≤ lowerHelicity v ρ T) ∧
      ((1+ε)*idealTemperature ρ ≤ T → lowerHelicity v ρ T = 0 ∧ upperHelicity v ρ T = 0) := by
  refine ⟨fun _ _ hρ hT => envelopes hv hρ hT,?_⟩
  intro ε he he'
  obtain ⟨d₁,c,h₁,hc,hl⟩ := positive hv hi he he'
  obtain ⟨d₂,h₂,hh⟩ := normal hv hi he
  exact ⟨min d₁ d₂,c,lt_min h₁ h₂,hc,fun ρ T hρ hd hT =>
    ⟨hl ρ T hρ (le_min_iff.mp hd).1 hT,hh ρ T hρ (le_min_iff.mp hd).2⟩⟩

theorem boundaries {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      {T : ℝ | 0 < T ∧ lowerHelicity v ρ T = 0}.Nonempty ∧ {T : ℝ | 0 < T ∧ 0 < upperHelicity v ρ T}.Nonempty ∧
      BddBelow {T : ℝ | 0 < T ∧ lowerHelicity v ρ T = 0} ∧ BddAbove {T : ℝ | 0 < T ∧ 0 < upperHelicity v ρ T} ∧
      0 < lowerBoundary v ρ ∧ (1-ε)*idealTemperature ρ ≤ lowerBoundary v ρ ∧
      lowerBoundary v ρ ≤ upperBoundary v ρ ∧ upperBoundary v ρ ≤ (1+ε)*idealTemperature ρ) ∧
    Tendsto (fun ρ => lowerBoundary v ρ / idealTemperature ρ) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ρ => upperBoundary v ρ / idealTemperature ρ) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨?_,ratio ?_,ratio ?_⟩
  · intro ε he he'
    filter_upwards [squeeze hv hi he he',self_mem_nhdsWithin] with ρ h hρ
    obtain ⟨hl,hu,bl,bu,h₁,h₂,h₃⟩ := h
    exact ⟨hl,hu,bl,bu,(mul_pos (sub_pos.mpr he') (ideal_pos hρ)).trans_le h₁,h₁,h₂,h₃⟩
  · intro ε he he'
    filter_upwards [squeeze hv hi he he'] with ρ h
    obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := h
    exact ⟨h₁,h₂.trans h₃⟩
  intro ε he he'
  filter_upwards [squeeze hv hi he he'] with ρ h
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := h
  exact ⟨h₁.trans h₂,h₃⟩

end Bulk.NearIdeal
