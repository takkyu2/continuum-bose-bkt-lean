module

public import Bulk.Matter
public import Bulk.Price

/-! # Uniform price of a particle in a subregion in either regime -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Matter

open MeasureTheory Classical
open scoped ENNReal

variable [ThermalWindow]

variable [κ : Regime]

theorem scale (D : ℝ) (hD : D ≤ Local.target ThermalWindow.upper) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ H, 0 < H → c * H ≤ D →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ, 0 < ρ → 1 / ρ < δ → ∀ (L : ℝ) (k : ℕ) [NeZero k],
      0 < L → energyUnit ≤ (L / k) ^ 2 * energyScale ρ → ∃ s : ℕ, 0 < s ∧
        (s : ℝ) ^ 2 ≤ 4 * H * ρ * (L / k) ^ 3 ∧
          ∀ m (x : Matter ρ m) n, BoxCost x.core L m k s (c * H * energyScale ρ) n := by
  rcases κ with ⟨κ⟩
  cases κ with
  | profile p hp =>
    letI : Profile := p
    letI : Local.Access := ⟨hp⟩
    letI : Regime := mild
    obtain ⟨c,hc,hc',h⟩ := Soft.exists_scale D hD
    refine ⟨c,hc,hc',fun H hH hH' => ?_⟩
    obtain ⟨δ,hδ,h⟩ := h H hH hH'
    refine ⟨δ,hδ,fun ρ hρ hρ' L k _ hL hs => ?_⟩
    obtain ⟨s,hs,hs',h⟩ := h ρ hρ hρ' L k hL hs
    refine ⟨s,hs,hs',fun m x => ?_⟩
    obtain ⟨he,hm⟩ := (show x.core = softCore ρ ∧ 1 ≤ m from x.cond)
    rw [he]
    exact h m hm
  | concentrated ω hw =>
    letI : Regime := narrow hw
    obtain ⟨c,hc,hc',h⟩ := Dense.exists_scale hw
    refine ⟨c,hc,hc',fun H hH _ => ?_⟩
    obtain ⟨δ,hδ,h⟩ := h H hH
    refine ⟨δ,hδ,fun ρ hρ hρ' L k _ hL hs => ?_⟩
    obtain ⟨s,hs,hs',h⟩ := h ρ hρ hρ' L k hL hs
    exact ⟨s,hs,hs',fun m x => h m x.core x.cond⟩

end Bulk.Matter
