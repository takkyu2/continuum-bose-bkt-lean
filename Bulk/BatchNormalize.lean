module

public import Bulk.BatchFlow

/-! # Normalizing the remaining amplitude without dividing by a vanishing mass -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s : X → ℝ}
  {g : X → ℂ} {p : ℝ}

def normalize (a : ℝ) (z : ℂ) := if ‖z‖ ≤ a then z / (a:ℂ) else 0

lemma norm_normalize (a : ℝ) (z : ℂ) : ‖normalize a z‖ ≤ 1 := by
  unfold normalize
  split
  · rename_i h
    rcases eq_or_ne a 0 with he|he
    · simp [he]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (abs_pos.mpr he),one_mul]
    exact h.trans (le_abs_self _)
  · simp

lemma normalize_mul {a : ℝ} {z : ℂ} (h : ‖z‖ ≤ a) : (a:ℂ)*normalize a z = z := by
  unfold normalize
  rw [ite_eq_left h]
  rcases eq_or_ne a 0 with he|he
  · rw [he] at h
    rw [norm_eq_zero.mp (le_antisymm h (norm_nonneg _)),zero_div,mul_zero]
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he)

lemma normalized {a : X → ℝ} {f : X → ℂ}
    (ha : Measurable a) (hf : Measurable f) (ha' : Still R a) (hf' : Still R f) :
    Probe R (fun x => normalize (a x) (f x)) := by
  refine ⟨?_,fun x y h => by simp only [ha' x y h,hf' x y h],fun x => norm_normalize _ _⟩
  exact Measurable.ite (measurableSet_le hf.norm ha) (hf.div ha.complex_ofReal) measurable_const

end Bulk.Batch
