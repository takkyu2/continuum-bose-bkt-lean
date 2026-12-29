module

public import Bulk.LocalRequirement
public import Bulk.LocalTax

/-! # Selecting the common volume allowance -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal


variable [Profile] [ThermalWindow] [Access]

theorem all_cost : ∃ H : ℝ, 1 ≤ H ∧
    ∀ {L ρ : ℝ} {m n k : ℕ} [NeZero k], 0 < L → 1 ≤ ρ → 1 ≤ m → 1 ≤ L/k →
    ∀ f : (Fin n → Space) → ℝ, IsTrial L (fun _ => Set.univ) f →
      (256*energyUnit) * (∫ X in cells (Fin n) L,
        charge L (ρ*(L/k)^3/8) (H*(ρ*(L/k)^3)) k X * f X ^ 2) ≤
        2⁻¹ * formEnergy L (energy (softCore ρ) L m) f := by
  obtain ⟨t⟩ := window Profile.measurable Access.supported
  let A := 16 * 256 * energyUnit
  have hu := energyUnit_pos
  have ha : 0 < A := by unfold A; positivity
  have hr : A * (radius ThermalWindow.upper)^2 ≤ 1 :=
    radius_bound _ _ (target_ge _)
  have hδ := t.gap
  have hη := t.pos
  let d := 2/t.δ
  have hd : 0 < d := by unfold d; positivity
  have hd' : 2/d ≤ t.δ := by unfold d;field_simp;exact le_rfl
  let H := 1 + (d+1)^3 * (A/t.η+1)
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  refine ⟨H,hH,fun {L ρ m n k} _ hL hρ hm hs f hf => ?_⟩
  have hρ₀ := one_pos.trans_le hρ
  have hb : (d+1)^3 * (A*ρ/t.η+1) * (L/k)^3 ≤ H*(ρ*(L/k)^3) := by
    calc
      _ ≤ (d+1)^3 * (A*ρ/t.η+ρ) * (L/k)^3 := by gcongr
      _ = (d+1)^3 * (A/t.η+1) * (ρ*(L/k)^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have h := all_boxes t Profile.measurable Profile.even ha hr hρ hm hL hd hd' hs
    (by positivity : 0 ≤ ρ*(L/k)^3/8) hb (FieldBound.isNice_of_isTrial hf)
  rw [show A/16 = 256*energyUnit by unfold A;ring] at h
  exact h

end Bulk.Local
