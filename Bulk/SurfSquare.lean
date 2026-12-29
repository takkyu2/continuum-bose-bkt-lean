module

public import Bulk.SurfGram

/-! # Exponential moment comparison by a finite-subset expansion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset
open scoped ENNReal Nat
variable {ι S Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [MeasurableSpace Ω]
  {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure Ω} [SigmaFinite μ]
  {A B : Finset ι} {c u : ℝ≥0∞}

variable {F : (ι → S) → Ω → ℝ≥0∞} {G : (ι → S) → (ι → S) → ℝ≥0∞}

def wave (ν : Measure S) (F : (ι → S) → Ω → ℝ≥0∞) (c : ℝ≥0∞) (p : Ω × (ι → S)) :=
  poly c univ fun A => arm ν F A p

lemma wave_meas (hF : Measurable (Function.uncurry F)) (c : ℝ≥0∞) :
    Measurable (wave ν F c) :=
  measurable_fun_sum _ fun A _ => measurable_const.mul (arm_meas hF A)

lemma one_side {g : Ω × (ι → S) → ℝ≥0∞} (hg : Measurable g)
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p, g p * wave ν F c p ∂μ.prod (law ν ι) =
      poly c univ fun A => ∫⁻ p, g p * arm ν F A p ∂μ.prod (law ν ι) := by
  simp only [wave,poly,Finset.mul_sum, mul_left_comm (g _) (c ^ _)]
  erw [lintegral_finsetSum _ (fun A _ => measurable_const.mul (hg.mul (arm_meas hF A)))]
  exact sum_congr rfl fun A _ => lintegral_const_mul _ (hg.mul (arm_meas hF A))

lemma positive (hF : Measurable (Function.uncurry F))
    (h : ∀ X Y, G X Y = ∫⁻ Z, F X Z * F Y Z ∂μ) (c : ℝ≥0∞) :
    (poly c univ (raw ν G))^2 ≤ raw ν G ∅ * poly (2*c+c^2) univ (raw ν G) := by
  have hm := Chessboard.sq_lintegral_mul_le (μ.prod (law ν ι))
    (arm_meas (ν:=ν) hF ∅) (wave_meas (ν:=ν) hF c)
  have hu (A : Finset ι) :
      (∫⁻ p, wave ν F c p * arm ν F A p ∂μ.prod (law ν ι)) =
        poly c univ fun B => raw ν G (A ∪ B) := by
    simp_rw [mul_comm (wave _ _ _ _)]
    erw [one_side (arm_meas (ν:=ν) hF A) hF]
    simp_rw [inner hF h]
  erw [one_side (arm_meas (ν:=ν) hF ∅) hF,inner hF h,one_side (wave_meas (ν:=ν) hF c) hF] at hm
  simp_rw [hu,inner hF h,empty_union,union_poly] at hm
  exact hm

end Bulk.Surf
