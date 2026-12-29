module

public import Bulk.Matter
public import Bulk.LocalCost

/-! # The local interaction bound for the full collection of populated boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Matter

open MeasureTheory Classical
open scoped ENNReal

variable [ThermalWindow]

variable [κ : Regime]

theorem all_cost : ∃ H δ : ℝ, 1 ≤ H ∧ 0 < δ ∧
    ∀ {L ρ : ℝ} {m n k : ℕ} [NeZero k], 0 < L → 1 ≤ ρ → 1/ρ < δ →
    ∀ x : Matter ρ m, 1 ≤ L/k →
    ∀ f : (Fin n → Space) → ℝ, IsTrial L (fun _ => Set.univ) f →
      (256*energyUnit) * (∫ X in cells (Fin n) L,
        Local.charge L (ρ*(L/k)^3/8) (H*(ρ*(L/k)^3)) k X * f X ^ 2) ≤
        2⁻¹ * formEnergy L (energy x.core L m) f := by
  rcases κ with ⟨κ⟩
  cases κ with
  | profile p hp =>
    letI : Profile := p
    letI : Local.Access := ⟨hp⟩
    letI : Regime := mild
    obtain ⟨H,hH,h⟩ := Local.all_cost
    refine ⟨H,1,hH,one_pos,fun {L ρ m n k} _ hL hρ _ x => ?_⟩
    obtain ⟨he,hm⟩ := (show x.core = softCore ρ ∧ 1 ≤ m from x.cond)
    rw [he]
    exact h hL hρ hm
  | concentrated ω hw =>
    letI : Regime := narrow hw
    obtain ⟨H,hH,h⟩ := Dense.all_cost hw energyUnit_pos
    exact ⟨H,_,hH,Dense.small_pos (one_pos.trans_le hH),
      fun {_ _ _ _ _} _ hL hρ hρ' x => h hL (one_pos.trans_le hρ) hρ' x.cond⟩

end Bulk.Matter
