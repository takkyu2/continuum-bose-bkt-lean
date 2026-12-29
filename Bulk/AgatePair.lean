module

public import Bulk.AgateCentral

/-! # Uniform convergence to one half inside the central winding window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Agate
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow Bright Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}
open Half.Fibre Half.Flux

theorem pair_limit (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (hH : 0 < H)
    (he : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ w : Wind, Central H (d*L/T) w → 0 < windProb v L T (n+1) w ∧
        |cond v L T w (Half.fraction (n:=n)) - 1/2| ≤ ε := by
  obtain ⟨d₁,hd₁,h₁⟩ := central_lower hv hi hA hH he
  obtain ⟨d₂,hd₂,h₂⟩ := pair_upper hv hi hA hH he
  refine ⟨min d₁ d₂,by positivity,fun d T hd hd' hT ht => ?_⟩
  obtain ⟨a,b⟩ := le_min_iff.mp hd'
  obtain ⟨P,hP,hp⟩ := h₁ d T hd a hT ht
  obtain ⟨Q,_,hq⟩ := h₂ d T hd b hT ht
  refine ⟨max P Q,hP.trans (le_max_left _ _),fun L n hL hn hn' w hw => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hL
  have hl := hp L n h1 hn hn' w hw
  obtain ⟨hw',hu⟩ := hq L n h2 hn hn' w hw
  exact ⟨hw',abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Bulk.Agate
