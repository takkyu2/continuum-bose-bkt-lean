module

public import Bulk.TurnSeparate

/-! # A single exclusion fraction controls all rows with linear degree -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn

open Route Survive

theorem room_fraction {κ B : ℝ} (hκ : 0 < κ) (hB : 1 ≤ B) :
    ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ κ ∧
      ∀ {ζ ρ : ℝ} {k : ℕ}, 0 < ζ → ρ*ζ^3=κ' → (k:ℝ) ≤ ρ →
        (k:ℝ)*loss B ζ ≤ 2*(min (lowerConst B/8) 1 / 8) := by
  have hB0 : 0 < B := by linarith
  have hl := lowerConst_pos hB
  let u := (4*Real.pi*(1/B))^(-(3/2:ℝ))*64
  have hu : 0 < u := by unfold u;positivity
  let p := 2*(min (lowerConst B/8) 1 / 8)
  have hp : 0 < p := by unfold p; positivity
  refine ⟨min κ (p/u),by positivity,min_le_left _ _,?_⟩
  intro ζ ρ k hz he hk
  rw [show (k:ℝ)*loss B ζ = ((k:ℝ)*ζ^3)*u by unfold loss u;ring]
  exact (le_div_iff₀ hu).mp ((mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ ζ^3)).trans
    (he.le.trans (min_le_right _ _)))

end Bulk.Turn
