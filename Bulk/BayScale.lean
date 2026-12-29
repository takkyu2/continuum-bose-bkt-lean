module

public import Bulk.BayAverage

/-! # Cancelling the mesh and the cost of a large Gaussian displacement -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}

def score (v : Space → ℝ≥0∞) (A R : ℝ) := unitCost (4*A) * floorRate R * strength v / 4
def rate (v : Space → ℝ≥0∞) (A R : ℝ) := min 1 (score v A R / 8)

lemma score_pos (ha : 0 < A) (hi : 0 < strength v) (R : ℝ) : 0 < score v A R := by
  have := unitCost_pos (show 0 < 4*A by positivity)
  have := floorRate_pos R
  unfold score; positivity

lemma rate_pos (ha : 0 < A) (hi : 0 < strength v) (R : ℝ) : 0 < rate v A R := by
  have := score_pos ha hi R
  unfold rate; positivity

lemma credit_eq (ha : 0 < A) (hi : 0 < strength v) (R : ℝ) (hh : 0 < h) (ht : 0 < t)
    (m : ℕ) (hm : 4 * (m:ℝ) * h = t) :
    credit v A R t h * m = ENNReal.ofReal (score v A R / √t) := by
  have hu := unitCost_pos (show 0 < 4*A by positivity)
  have hf := floorRate_pos R
  unfold credit yieldRate score
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hu.le,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have he : (m:ℝ) = t/(4*h) := by field_simp; linarith
  rw [he];field_simp

lemma pay (ha : 0 < A) (hi : 0 < strength v) (R : ℝ) (hh : 0 < h) (ht : 1 ≤ t)
    (m : ℕ) (hm : 4 * (m:ℝ) * h = t) :
    risk v A R t h m * ENNReal.ofReal (1 + rate v A R / √t) ≤
      returnFactor (credit v A R t h) m := by
  have ht' := zero_lt_one.trans_le ht
  have ha' := score_pos ha hi R
  have hr := rate_pos ha hi R
  rw [risk,returnFactor,credit_eq ha hi R hh ht' m hm,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have hb : rate v A R / √t ≤ 1 := div_le_one_of_le₀
    ((min_le_left _ _).trans (Real.one_le_sqrt.mpr ht)) (by positivity)
  have hu : rate v A R / √t ≤ (score v A R / 8) / √t :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ score v A R / √t by positivity),
      show (score v A R / 8) / √t = score v A R / √t * (1/8) by ring,
      show 0 ≤ score v A R / √t by positivity]

lemma risk_ne (v : Space → ℝ≥0∞) (A R t h : ℝ) (m : ℕ) :
    risk v A R t h m ≠ 0 ∧ risk v A R t h m ≠ ∞ := by
  unfold risk credit yieldRate
  constructor
  · simp
  · finiteness

end Bulk.Bay
