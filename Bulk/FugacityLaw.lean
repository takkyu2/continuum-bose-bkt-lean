module

public import Bulk.TagMax
public import Bulk.TagTransfer

/-! # The marked cycle law on the continuum and on the mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Finset Tag
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n i : ℕ}

open BoseGas2D.Gas (orbit)

def len (v : Space → ℝ≥0∞) (L T : ℝ) (n k : ℕ) :=
  tagMean v L T n (fun j => if j = k then 1 else 0)

def partZ (v : Space → ℝ≥0∞) (L : ℝ) (n : ℕ) := (partitionFunction v L 1 n 0).re

lemma partZ_pos (hv : IsRepulsive v) (hL : 0 < L) (k : ℕ) : 0 < partZ v L k :=
  Tag.partition_pos hv hL one_pos k

lemma len_nn (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n k : ℕ) :
    0 ≤ len v L T n k := by
  rw [← mean_const hv hL hT (n+1) 0]
  exact Tag.mono hv hL hT fun _ => by split <;> norm_num

lemma len_sum (v : Space → ℝ≥0∞) (L T : ℝ) (n B : ℕ) :
    ∑ i ∈ range B, len v L T n (i+1) =
      tagMean v L T n (fun j => if j ≤ B then 1 else 0) := by
  simp only [len,tagMean,mean_eq,mass,← sum_div,← mul_sum]
  rw [sum_comm]
  congr 2
  refine sum_congr rfl fun π _ => ?_
  rw [← sum_mul]
  have hp := BoseGas2D.Gas.Tag.size π 0
  set k := (orbit π 0).card
  by_cases h : k ≤ B
  · rw [sum_eq_single_of_mem (k-1) (mem_range.mpr (by omega))]
    · simp [Nat.sub_add_cancel (show 1 ≤ k by omega),h]
    · exact fun i _ hi => if_neg (by omega)
  · rw [if_neg h]
    congr 1
    refine Finset.sum_eq_zero ?_
    intro i hi
    exact if_neg (by have := mem_range.mp hi; omega)

lemma total_len (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    ∑ i ∈ range (n+1), len v L T n (i+1) = 1 := by
  rw [len_sum]
  refine Eq.trans ?_ (mean_const hv hL hT (n+1) 1)
  unfold tagMean
  congr 1
  funext π _
  simp [((Finset.card_le_univ (orbit π 0)).trans (Fintype.card_fin _).le)]

lemma extract (hv : IsRepulsive v) (L : ℝ) (hT : 0 < T) (m j : ℕ) (hi : i ≤ n) :
    ((n+1:ℕ):ℝ≥0∞) * Tag.z v L T m j
        (fun π : Perm (Fin (n+1)) => if (orbit π 0).card = i+1 then 1 else 0) =
      term v L T m j (n-i) (i+1) := by
  have h := Tag.sum_eq hv L hT m j n (fun k => if k = i+1 then 1 else 0)
  rw [h,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
  · simp
  · intro b _ hb
    simp [hb]

end Bulk.Fugacity
