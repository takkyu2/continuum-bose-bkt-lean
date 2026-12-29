module

public import Bulk.ShiftMissing

/-! # Filtering the squared Fourier norms at fixed divergence -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate
open BoseGas2D.Gas.Phase

open Planar Currents
variable {X Δ : Type} [Fintype X] {D : X → Δ} {u : X → ℝ} {r : ℝ} {A : Finset X}
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {ν : Measure Y}
  {χ : X → Y → ℂ} {T : Y → ℂ} [DecidableEq Δ]

def sector (χ : X → Y → ℂ) (D : X → Δ) (c : X → ℂ) (y : Y) :=
  ∑ d ∈ univ.image D, part χ D c d y * conj (part χ D c d y)

def readout (ν : Measure Y) (T : Y → ℂ) (χ : X → Y → ℂ) (D : X → Δ) (c : X → ℂ) :=
  ∫ y, T y * sector χ D c y ∂ν

theorem Missing.filtered (h : Missing D u r A) (hν : IsProbabilityMeasure ν)
    (hχ : ∀ x, Continuous (χ x)) (hT : Measurable T) (hT1 : ∀ y, ‖T y‖ ≤ 1) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (t : ι → ℝ),
      ∑ i, wave (r*t i) * readout ν T χ D (kept u A (t i)) = 0 := by
  obtain ⟨ι,fi,ne,t,ht⟩ := h.cancel
  refine ⟨ι,fi,ne,t,?_⟩
  have hh (c : X → ℂ) : Continuous (sector χ D c) := by
    have hc := continuous_part (D:=D) hχ c
    exact continuous_finsetSum _ fun d _ => (hc d).mul (Complex.continuous_conj.comp (hc d))
  unfold readout
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ =>
    (integrable_test (ν:=ν) hT hT1 (hh (kept u A (t i)))).const_mul _]
  refine Eq.trans ?_ (integral_zero Y ℂ (μ:=ν))
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [mul_left_comm (wave _) (T y),← mul_sum]
  have hzero : ∑ i, wave (r*t i) * sector χ D (kept u A (t i)) y = 0 := by
    unfold sector
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun d _ => ?_
    simp_rw [← mul_assoc]
    exact ht d (fun x => χ x y)
  rw [hzero,mul_zero]

end Bulk.RelayShift
