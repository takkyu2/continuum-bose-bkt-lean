module

public import Bulk.CoveAbsorb
public import Bulk.CoveShift

/-! # Paying the current hit while reserving the later hits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

open Half

lemma pair_low (hv : IsRepulsive v) (hL : 0 < L) (p q : Space) :
    (v (q-p)).toReal ≤ energy v L (cutoff hv hL) (duo p q) := by
  have h (x : Space) : pairValue v L x ≤ (cutoff hv hL : ℝ≥0∞) :=
    (has_height hv hL).choose_spec x
  have hk : v (q-p) ≤ pairValue v L (q-p) := by
    rw [pairValue_eq hv.even]
    simpa [Unfold.period_zero] using (ENNReal.le_tsum (f := fun a => v (q-p + period L a)) 0)
  have hh := ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (h _)) hk
  have hz {k : ℕ} (i : Fin k) : (0 : Fin (k+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  have he : pairValue v L (p-q) = pairValue v L (q-p) := by rw [← neg_sub q p,pairValue_neg]
  simp only [energy,Fin.sum_univ_succ,Fin.succ_ne_zero,hz,Fin.succ_inj,↓reduceIte,univ_eq_empty,
    sum_empty,zero_add,add_zero,min_eq_left (h _),duo,put_zero,put_succ,he]
  linarith

lemma discount (hv : IsRepulsive v) (hc : Cover v A) (hL : 0 < L) (hh : 0 < h) (hh' : h ≤ 1)
    (j : ℕ) (p q y : Space) {R : ℝ≥0∞}
    (hr : R + ENNReal.ofReal (unitCost A) * (ENNReal.ofReal h * later v h j p q y) ≤
      walk (((j+1:ℕ):ℝ)*h) p y) :
    keep v L h (cutoff hv hL) p q * R +
      ENNReal.ofReal (unitCost A) * (ENNReal.ofReal h * allHits v h j p q y) ≤
      walk (((j+1:ℕ):ℝ)*h) p y := by
  have hw : h * (v (q-p)).toReal ≤ A := by
    refine (mul_le_of_le_one_left ENNReal.toReal_nonneg hh').trans ?_
    exact ENNReal.toReal_le_of_le_ofReal hc.pos.le (hc.cap _)
  have hu := mul_le_mul_of_nonneg_left (pair_low hv hL p q) hh.le
  have hp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hc.cap (q-p))
  have h₀ := absorb hc.pos hw hu (by positivity) (later_cap hv hc hh j p q y) hr
  rw [ENNReal.ofReal_mul hh.le,ENNReal.ofReal_toReal hp] at h₀
  rw [keep,neg_mul,allHits,hit,mul_add,mul_comm (walk _ _ _) (v _),← mul_assoc (ENNReal.ofReal h)]
  exact h₀

end Bulk.Cove
