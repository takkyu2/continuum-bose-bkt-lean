module

public import Bulk.SpreadAdvance

/-! # Beginning the iteration below the original repulsion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

variable {φ : Space → ℝ}

theorem base (hv : Measurable v) (ha : 0 ≤ A) (hL : 0 < L) (n m : ℕ) :
    Pays v L m (clip (n:=n) v L A m) 1 := by
  intro f hf
  exact (start hv ha hL hf m).trans (mul_le_mul_of_nonneg_right (by norm_num [factor])
    (energy_pos hv hL hf m))

lemma below_pair (he : ∀ x, v (-x) = v x) (L : ℝ) (x : Space) :
    v x ≤ pairValue v L x := by
  rw [pairValue_eq he]
  have hz : period L 0 = 0 := by ext; simp [period]
  simpa only [hz,add_zero] using
    le_tsum (fun y => v (x + period L y)) 0

lemma initial (he : ∀ x, v (-x) = v x) (g : Seed φ A r M)
    (hb : ∀ x, ENNReal.ofReal (φ x) ≤ v x) (hm : A ≤ m) (L : ℝ) (n : ℕ) :
    Protect (clip (n:=n) v L A m) φ := by
  intro i j hij X
  refine le_min (g.cap _) (le_trans ?_ (single_le_sum
    (f := fun j => term v L m i j X) (fun k _ => term_nonneg i k X) (mem_univ j)))
  rw [term, ite_eq_right hij]
  have ha (x : Space) : ENNReal.ofReal (φ x) ≤ (m : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal ((g.cap x).trans hm)
  have ht := ENNReal.toReal_mono
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (min_le_right _ _))
    (le_min ((hb (X i - X j)).trans (below_pair he L _)) (ha _))
  rwa [ENNReal.toReal_ofReal (g.nn _)] at ht

end Bulk.Spread
