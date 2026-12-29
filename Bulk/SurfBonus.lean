module

public import Bulk.SurfPoly

/-! # The source at a constant orbital and its linear statistic -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset
open scoped ENNReal Nat
variable {ι S Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [MeasurableSpace Ω]
  {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure Ω} [SigmaFinite μ]
  {A B : Finset ι} {c u : ℝ≥0∞}

variable {F : Finset ι → ℝ≥0∞} {a t : ℝ}

def bonus (t : ℝ) := ENNReal.ofReal (Real.exp t - 1)

lemma bonus_twice (ht : 0 ≤ t) : bonus (2*t) = 2*bonus t+(bonus t)^2 := by
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  rw [bonus,bonus,← ENNReal.ofReal_pow he,← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity),
    two_mul,Real.exp_add]
  congr 1;ring

lemma linear (F : Finset ι → ℝ≥0∞) (A : Finset ι) :
    F ∅ + c * ∑ i ∈ A, F {i} ≤ poly c A F := by
  induction A using Finset.induction_on with
  | empty => simp [poly]
  | @insert i A hi ih =>
    have h : F {i} ≤ poly c A (fun S => F (insert i S)) := by
      have hm : (∅ : Finset ι) ∈ A.powerset := mem_powerset.mpr (empty_subset _)
      refine le_trans ?_ (single_le_sum (f:=fun S => c^S.card * F (insert i S))
        (fun _ _ => zero_le) hm)
      simp
    rw [poly_insert hi,sum_insert hi,mul_add,add_left_comm]
    exact add_le_add (mul_le_mul_right h _) ih

lemma initiate (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hs : ENNReal.ofReal a * F ∅ ≤ ∑ i, F {i}) :
    ENNReal.ofReal (1+t*a) * F ∅ ≤ poly (bonus t) univ F := by
  rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one,add_mul,one_mul,
    ENNReal.ofReal_mul ht,mul_assoc]
  exact le_trans (add_le_add_right (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp t] : t ≤ Real.exp t - 1))
    hs) _) (linear _ _)

end Bulk.Surf
