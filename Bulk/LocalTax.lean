module

public import Bulk.LocalCollect

/-! # A quadratic form bound for a field on all boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

variable {w : Space → ℝ≥0∞} {r ρ L A : ℝ} {n m : ℕ}
open FieldBound
variable {k : ℕ} [NeZero k] {d M b : ℝ}

theorem all_boxes (u : Window w r) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (ha : 0 < A) (hr : A * r^2 ≤ 1) (hρ : 1 ≤ ρ) (hm : 1 ≤ m) (hL : 0 < L)
    (hd : 0 < d) (hd' : 2/d ≤ u.δ) (hs : 1 ≤ L/k) (hM : 0 ≤ M)
    (hb : (d+1)^3 * (A*ρ/u.η+1) * (L/k)^3 ≤ b)
    {f : (Fin n → Space) → ℝ} (hf : IsNice L f) :
    (A/16) * (∫ X in cells (Fin n) L, charge L M b k X * f X ^ 2) ≤
      2⁻¹ * formEnergy L (energy (scaled w ρ) L m) f := by
  have hv : Measurable (scaled w ρ) := hw.const_mul _
  obtain ⟨B,hB⟩ := (charge_pot (n:=n) hL M b k).bounded
  have hi := hf.sq.integrableOn_mul hL (charge_pot hL M b k).measurable hB
  have h₁ := setIntegral_mono_on (hi.const_mul (A * volume.real u.K))
    (product u hv ha.le hf hL m).integral_prod_left (measurableSet_cells _)
    (fun X hX => by
      dsimp only [Function.uncurry]
      rw [← mul_assoc,integral_mul_const]
      exact mul_le_mul_of_nonneg_right (collected u hw he ha hρ hm hL hd hd' hs hM hb X hX)
        (sq_nonneg _))
  have h₂ := h₁.trans (averaged u hv ha.le hf hL m hr)
  rw [integral_const_mul] at h₂
  have h₃ : 0 ≤ formEnergy L (energy (scaled w ρ) L m) f := by
    unfold formEnergy
    exact integral_nonneg fun X => add_nonneg (gradSq_nonneg f X)
      (mul_nonneg (Limit.energy_nonneg _ _ _ X) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (show 0 < volume.real u.K by linarith [u.mass,u.half])
  linarith only [h₂,mul_le_mul_of_nonneg_right u.half h₃]

end Bulk.Local
