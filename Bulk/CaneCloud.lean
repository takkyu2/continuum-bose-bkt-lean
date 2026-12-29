module

public import Bulk.CaneFar
public import Bulk.CaneSites

/-! # A common majorant for the inner starts and the endpoints of an open chain -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cane
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Inlet
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space} {U V B K H : ℝ≥0∞}

def cloud (L R : ℝ) (O : Fin m → Space) (p : Space) :=
  ∑ j, (disk L (4*R) (O j) p + mix L R (O j) p)

@[fun_prop] lemma cloud_meas (L R : ℝ) (O : Fin m → Space) :
    Measurable (cloud L R O) := by unfold cloud;fun_prop

lemma sum_influence (L R : ℝ) (O : Fin m → Space) (p : Space) :
    ∑ j, influence L R (O j) p ≤ cloud L R O p :=
  sum_le_sum fun j _ => max_le le_self_add (le_add_left le_rfl)

lemma cover (hR : 0 < R) (L : ℝ) (O : Fin m → Space) (p : Space) :
    roots L R O p ≤ cloud L R O p := by
  exact sum_le_sum fun j _ => le_add_right (disk_mono (by linarith) _ _ _)

lemma move (h : Separated L R O) (z p : Space) :
    (∑ j, disk L (4*R) (O j-z) p) ≤ 1 := by
  refine le_trans (le_of_eq ?_) (h (p+z))
  refine sum_congr rfl fun j _ => ?_
  simp [disk,Inside,show p - (O j-z) = p+z-O j by abel]

lemma cloud_le (h : Separated L R O) (hR : 0 < R) (p : Space) :
    cloud L R O p ≤ 2 := by
  rw [cloud,sum_add_distrib,show (2:ℝ≥0∞)=1+1 by norm_num]
  refine add_le_add (h p) ?_
  simp only [mix]
  have hm (j : Fin m) : Measurable (fun z => walk (R^2) 0 z * disk L (4*R) (O j-z) p) :=
    by fun_prop
  rw [← lintegral_finsetSum _ (fun i _ => hm i),← walk_int (pow_pos hR 2) 0]
  refine lintegral_mono fun z => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right' (move h _ _)

def field (L R : ℝ) (O : Fin m → Space) (p : Space) := (cloud L R O p).toReal

lemma field_val (h : Separated L R O) (hR : 0 < R) (p : Space) :
    cloud L R O p = ENNReal.ofReal (field L R O p) :=
  (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by norm_num) (cloud_le h hR p))).symm

end Bulk.Cane
