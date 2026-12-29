module

public import Bulk.ReefTorus

/-! # One-label increments sum to at most twice the joint increment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}

lemma masked_ge (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (S : Finset (Fin n))
    (P Q : Vec Space n) :
    (Half.heat hv hL ht n).1 P Q ≤ masked hv hL ht S P Q := by
  rw [← masked_empty]
  exact ENNReal.tsum_le_tsum fun u => lift_mono hv L ht _ P _ (empty_subset S)

lemma masked_one (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (i : Fin (n+1))
    (P Q : Vec Space (n+1)) :
    masked hv hL ht {i} P Q = (release hv hL ht i).1 P Q := by
  have he := masked_rel hv hL ht {0} P Q (swap 0 i)
  rw [image_singleton,swap_apply_left,masked_split hv hL ht (mem_singleton_self _),
    lower_one,masked_empty] at he
  rw [← he,release,relabel_val,wide_val,one_mul]

lemma masked_count (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (P Q : Vec Space (n+1)) (D : Finset (Fin (n+1))) :
    (∑ i ∈ D, (release hv hL ht i).1 P Q) + 2*(Half.heat hv hL ht (n+1)).1 P Q ≤
      D.card * (Half.heat hv hL ht (n+1)).1 P Q + 2*masked hv hL ht D P Q := by
  simp_rw [← masked_one,← masked_empty hv hL ht,masked]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
    ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add,← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun u => lift_count hv L ht (cutoff hv hL) P _ D

end Bulk.Reef
