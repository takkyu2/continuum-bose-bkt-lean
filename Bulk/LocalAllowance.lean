module

public import Bulk.LocalWindow

/-! # Choose the translation length before the capacity -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal


variable {w : Space → ℝ≥0∞} {r D u A H d ρ c : ℝ}

theorem allowance (t : Window w r) (hu : 0 < u) :
    ∃ (d c : ℝ), 0 < d ∧ 2/d ≤ t.δ ∧ 0 < c ∧ c ≤ 1 ∧
      (d+1)^3 * (32*c*u) ≤ t.η := by
  have hδ := t.gap
  have hη := t.pos
  let d := 2/t.δ
  have hd : 0 < d := by unfold d; positivity
  let c := min 1 (t.η / ((d+1)^3 * 32 * u))
  refine ⟨d,c,hd,?_,by unfold c; positivity,min_le_left _ _,?_⟩
  · unfold d
    field_simp
    exact le_rfl
  · have h := (le_div_iff₀ (by positivity : 0 < (d+1)^3 * 32 * u)).mp
      (show c ≤ t.η / ((d+1)^3 * 32 * u) from min_le_right _ _)
    linarith only [h]

theorem budget (t : Window w r) (hu : 0 < u) (hH : 0 < H)
    (hd : 0 < d) (hc : 0 < c) (hk : (d+1)^3 * (32*c*u) ≤ t.η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ, 0 < ρ → 1 / ρ < ε →
      1 ≤ ρ ∧ 1 ≤ H * ρ ∧ (d+1)^3 * (16*(c*H)*u*ρ/t.η+1) ≤ H*ρ := by
  have hη := t.pos
  let A := 16*(c*H)*u
  have hA : 0 < A := by unfold A; positivity
  refine ⟨min 1 (min H (A/t.η)),by positivity,fun ρ hρ hε => ?_⟩
  rw [lt_min_iff,lt_min_iff] at hε
  have ha : 1 < A*ρ/t.η := by
    rw [mul_div_right_comm]
    exact (div_lt_iff₀ hρ).mp hε.2.2
  refine ⟨by simpa using ((div_lt_iff₀ hρ).mp hε.1).le,
    ((div_lt_iff₀ hρ).mp hε.2.1).le,?_⟩
  calc
    _ ≤ (d+1)^3 * (A*ρ/t.η + A*ρ/t.η) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl ha.le) (by positivity)
    _ = (d+1)^3 * (32*c*u) * (H*ρ) / t.η := by unfold A;ring
    _ ≤ _ := (div_le_iff₀ hη).mpr ((mul_le_mul_of_nonneg_right hk
      (by positivity : 0 ≤ H*ρ)).trans_eq (mul_comm _ _))

end Bulk.Local
