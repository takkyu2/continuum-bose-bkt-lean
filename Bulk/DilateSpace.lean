module

public import Bulk.Model

/-! # Jacobian on the configuration space -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

theorem dimension (n : ℕ) : finrank ℝ (Fin n → Space) = 3*n := by
  simp [Module.finrank_pi_fintype,Space,mul_comm]

theorem integral_on_space (hb : 0 < b) (f : (Fin n → Space) → ℝ) :
    (∫ X, f X) = b^(3*n) * ∫ X, f (b • X) := by
  rw [Measure.integral_comp_smul_of_nonneg volume f b (hR:=hb.le),dimension,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem cell_iff (hb : 0 < b) (y : Space) :
    b • y ∈ cell (b*L) ↔ y ∈ cell L := by
  simp only [cell, mem_ofPred_eq,PiLp.smul_apply,smul_eq_mul,mem_Ico]
  exact forall_congr' fun i => and_congr (mul_nonneg_iff_of_pos_left hb) (mul_lt_mul_iff_right₀ hb)

theorem cells_image (hb : 0 < b) (L : ℝ) (n : ℕ) :
    b • {X : Fin n → Space | ∀ i, X i ∈ cell L} =
      {X : Fin n → Space | ∀ i, X i ∈ cell (b*L)} := by
  ext X
  constructor
  · rintro ⟨Y,hY,rfl⟩ i
    exact (cell_iff hb (Y i)).mpr (hY i)
  · intro hX
    refine ⟨b⁻¹ • X,?_,smul_inv_smul₀ hb.ne' _⟩
    intro i
    exact (cell_iff hb _).mp (by rw [Pi.smul_apply,smul_inv_smul₀ hb.ne'];exact hX i)

theorem integral_cells {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hb : 0 < b)
    (L : ℝ) (f : (Fin n → Space) → F) :
    (∫ X in {Y : Fin n → Space | ∀ i, Y i ∈ cell (b*L)}, f X) =
      b^(3*n) • (∫ X in {Y : Fin n → Space | ∀ i, Y i ∈ cell L}, f (b • X)) := by
  rw [Measure.setIntegral_comp_smul_of_pos volume f _ hb,dimension,cells_image hb,
    smul_inv_smul₀ (by positivity)]

end Bulk.Dilate
