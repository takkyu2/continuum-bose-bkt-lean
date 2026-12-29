module

public import Bulk.SurfSquare

/-! # Homogeneity and the Gram representation of the replacement polynomial -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset
open scoped ENNReal Nat
variable {ι S Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [MeasurableSpace Ω]
  {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure Ω} [SigmaFinite μ]
  {A B : Finset ι} {c u : ℝ≥0∞}

def Square (F : Finset ι → ℝ≥0∞) :=
  ∀ c, (poly c univ F)^2 ≤ F ∅ * poly (2*c+c^2) univ F

lemma Square.scale {F : Finset ι → ℝ≥0∞} (h : Square F) (a : ℝ≥0∞) :
    Square (fun A => a * F A) := by
  intro c
  rw [poly_mul,poly_mul,mul_pow]
  exact (mul_le_mul_right (h c) _).trans_eq (by ring)

theorem gram {F : (ι → S) → Ω → ℝ≥0∞} {G : (ι → S) → (ι → S) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (hu : u ≠ 0) (hu' : u ≠ ∞)
    (h : ∀ X Y, u * G X Y = ∫⁻ Z, F X Z * F Y Z ∂μ) :
    Square (raw ν G) := by
  have h1 : Square (raw ν (fun X Y => u * G X Y)) := positive hF h
  have h2 (A : Finset ι) : u⁻¹ * raw ν (fun X Y => u * G X Y) A = raw ν G A := by
    simp only [raw,lintegral_const_mul' _ _ hu',← mul_assoc,ENNReal.inv_mul_cancel hu hu',one_mul]
  simpa only [h2] using h1.scale u⁻¹

end Bulk.Surf
