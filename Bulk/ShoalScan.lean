module

public import Bulk.ShoalMile

/-! # Adding the motion cost to the count of other occupants -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def scan (L D : ℝ) (k : ℕ) (o : Space) (I : Finset (Fin j)) (c : ℝ≥0∞) (i : Fin n)
    (W : Paths n j) :=
  tagged L k I c i W + c * mile I D o i W

lemma scan_meas (L D : ℝ) (k : ℕ) (o : Space) (I : Finset (Fin j)) (c : ℝ≥0∞) (i : Fin n) :
    Measurable (scan L D k o I c i) :=
  (tagged_meas _ _ _ _ _).add ((mile_meas _ _ _ _).const_mul _)

lemma scan_sum (hL : 0 < L) (hD : 0 < D) [NeZero k] (o : Space) (S : Finset (Fin n))
    (W : Paths n j) (hs : 2*capacity L D k ≤ S.card) (I : Finset (Fin j)) (c : ℝ≥0∞) :
    S.card * returnFactor c I.card ≤ ∑ i ∈ S, scan L D k o I c i W := by
  have hm : (I.card:ℝ≥0∞) * (S.card * ENNReal.ofReal (1/2)) ≤
      ∑ i ∈ S, (Bay.load L k I i W + mile I D o i W) := by
    simp only [Bay.load,mile,distance,gate,← sum_add_distrib]
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun r _ => flag_local hL hD o S (atTime W r.succ) hs
  simp only [scan,tagged,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_mul,← mul_sum]
  rw [sum_add_distrib] at hm
  refine le_trans ?_ (le_of_eq (a:=S.card + c *
    ((∑ i ∈ S, Bay.load L k I i W) + ∑ i ∈ S, mile I D o i W)) (by ring))
  exact le_trans (le_of_eq (by unfold returnFactor;ring))
    (add_le_add (le_refl (S.card:ℝ≥0∞)) (mul_le_mul_right hm c))

end Bulk.Shoal
