module

public import Bulk.SurfSquare
public import Bulk.SurfBonus

/-! # Refining dyadically to a lower bound by the mean occupation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset
open scoped ENNReal Nat
variable {ι S Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [MeasurableSpace Ω]
  {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure Ω} [SigmaFinite μ]
  {A B : Finset ι} {c u : ℝ≥0∞}

open Filter Topology

variable {F : Finset ι → ℝ≥0∞} {a t : ℝ}

lemma amplification (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hm : F ∅ ≠ 0) (hfin : F ∅ ≠ ∞)
    (hs : ENNReal.ofReal a * F ∅ ≤ ∑ i, F {i})
    (h : ∀ c, (poly c univ F)^2 ≤ F ∅ * poly (2*c+c^2) univ F) (k : ℕ) :
    ENNReal.ofReal ((1+(t*a)/((2^k:ℕ):ℝ))^(2^k:ℕ)) * F ∅ ≤ poly (bonus t) univ F := by
  induction k generalizing t with
  | zero => simpa using initiate ha ht hs
  | succ k ih =>
    have h1 := ih (show 0 ≤ t/2 by positivity)
    have h2 := (pow_le_pow_left' h1 2).trans (h (bonus (t/2)))
    rw [← bonus_twice (show 0 ≤ t/2 by positivity),mul_div_cancel₀ _ (by norm_num),mul_pow,
      ← ENNReal.ofReal_pow (by positivity),← pow_mul,pow_two (F ∅),← mul_assoc] at h2
    apply (ENNReal.mul_le_mul_iff_left hm hfin).mp
    rw [mul_comm (F ∅) (poly _ _ _)] at h2
    rw [pow_succ]
    have he : t*a / ((2^k*2:ℕ):ℝ) = t/2*a/((2^k:ℕ):ℝ) := by
      push_cast;ring
    rw [he]
    exact h2

theorem jensen (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hm : F ∅ ≠ 0) (hfin : F ∅ ≠ ∞)
    (hs : ENNReal.ofReal a * F ∅ ≤ ∑ i, F {i})
    (h : ∀ c, (poly c univ F)^2 ≤ F ∅ * poly (2*c+c^2) univ F) :
    ENNReal.ofReal (Real.exp (t*a)) * F ∅ ≤ poly (bonus t) univ F := by
  have hu : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hl := (Real.tendsto_one_add_div_pow_exp (t*a)).comp hu
  have h' := ENNReal.tendsto_ofReal (hl.mul_const (F ∅).toReal)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_toReal hfin] at h'
  refine le_of_tendsto' h' fun k => ?_
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hfin]
  exact amplification ha ht hm hfin hs h k

end Bulk.Surf
