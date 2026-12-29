module

public import Bulk.RushPay
public import Bulk.CaneBill

/-! # A packing statistic that satisfies the nonlinear comparison -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rush
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Filter Topology Lagoon Current Pond Cane
open scoped ENNReal Nat
open Classical
variable {L T t s a b h c d ε R A K : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space}
    {S : Finset (Fin n)}

def indicator (L R : ℝ) (o p : Space) : ℝ := if Inside L (2*R) o p then 1 else 0

lemma through (h : Separated L R O) (hR : 0 < R) (p : Space) :
    (∑ j, indicator L R (O j) p) ≤ 1 := by
  apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
  rw [ENNReal.ofReal_one,ENNReal.ofReal_sum_of_nonneg (by intro i _;unfold indicator;split <;> simp)]
  refine le_trans ?_ (roots_le h hR p)
  refine sum_le_sum fun j _ => ?_
  unfold indicator disk;split <;> simp

lemma sum_num (h : Separated L R O) (hR : 0 < R) (P : Vec Space n) :
    (∑ j, num L R (O j) P) ≤ n := by
  unfold num
  rw [sum_comm]
  exact (sum_le_sum (s:=univ) fun i _ => through h hR (P i)).trans_eq (by simp)

lemma fits (h : Separated L R O) (hR : 0 < R) (b K : ℝ) :
    Reed.Fits (damage L R b K O) (roots L R O) (witness L R b (ENNReal.ofReal K) O) := by
  constructor
  · exact fun P => sum_nonneg fun j _ => loss_nn _ _ _ _ _ P
  · intro n
    refine Finset.measurable_sum _ fun j _ => ?_
    unfold loss trim
    have hn := num_meas L R (O j) n
    have hr := rank_meas L R b (O j) n
    exact (hn.sub hr).min (measurable_const.max (measurable_const.sub hn))
  · intro n P σ
    simp only [damage,loss,num_perm,rank_perm]
  · intro n P
    exact (sum_le_sum fun j _ => loss_le _ _ _ _ _ P).trans (sum_num h hR P)
  · intro n P p
    rw [damage,damage,← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ (through h hR p))
    exact sum_le_sum fun j _ => loss_put L R b K (O j) p P
  · exact fun P => collect _ _ _ _ _ P

end Bulk.Rush
