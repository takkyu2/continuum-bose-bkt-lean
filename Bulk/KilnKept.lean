module

public import Bulk.KilnHalf

/-! # Normalized law with the terminal test -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Kiln
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Cabin
variable {q M ξ : ℝ} {U₁ U₂ : Finset Space}
variable {F : Plan ha v C R L h r s A H b M D ε ξ q}


lemma upper (hv : Measurable v) (ha : a+1 = (k+1)*(j+1)) (L h r ε : ℝ) (l : ℕ)
    (E : Paths m j) (U₁ U₂ : Finset Space) (x y : Space) :
    value ha v L h r ε l E U₁ U₂ x y ≤ lump ha v L h r l E x y :=
  le_trans (le_add_of_nonneg_right (show 0 ≤ missed ha v L h r ε l E U₁ U₂ x y from bot_le)) (divide hv ..).le

lemma low (F : Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Pair L h r s H b D (k+1) E U₁ U₂ x y) (l : ℕ) :
    ENNReal.ofReal (reward s C A H/2 * crest (duration h a)) ≤
      value ha v L h r ε l E U₁ U₂ x y := by
  refine le_trans ?_ (F.half e l)
  refine le_trans ?_ (mul_le_mul_right (F.bound e.toLink l) _)
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

lemma pos (F : Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Pair L h r s H b D (k+1) E U₁ U₂ x y) (l : ℕ) :
    0 < value ha v L h r ε l E U₁ U₂ x y :=
  lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<1/2)).ne' (F.pos e.toLink l).ne') (F.half e l)

lemma fin (F : Fit ha v C R L h r s A H) (ε : ℝ) (l : ℕ) (E : Paths m j)
    (U₁ U₂ : Finset Space) (x y : Space) :
    value ha v L h r ε l E U₁ U₂ x y ≠ ∞ :=
  ne_top_of_le_ne_top (F.fin l E x y) (upper F.meas ..)

def law (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r ε : ℝ) (l : ℕ)
    (E : Paths m j) (U₁ U₂ : Finset Space) (x y : Space) :=
  (value ha v L h r ε l E U₁ U₂ x y)⁻¹ •
    (room ha L h r x y).withDensity (weight v L h r ε l E U₁ U₂ x y)

lemma prob (F : Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Pair L h r s H b D (k+1) E U₁ U₂ x y) (l : ℕ) :
    IsProbabilityMeasure (law ha v L h r ε l E U₁ U₂ x y) := by
  constructor
  rw [law,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel (pos F e l).ne' (fin F.toFit ε l E U₁ U₂ x y)

end Bulk.Kiln
