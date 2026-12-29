module

public import Bulk.FlockHope

/-! # Transferring the score while preserving the list of disjoint cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Net Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ} {ε : ℝ}

variable (r : ℕ) [NeZero r]
variable {d : ℕ} {η : ℝ}

lemma sendDown (h : Rare G (sites G (l+k) x) p P) (hb : Budget b m a p q K)
    (he : 0 ≤ ε) (hs : Scale b m a P.card k ε) (ht : T ⊆ P)
    (hy : y ∈ descend b l x) (hc : sites G k y ⊆ sites G (l+k) x) :
    merit r G T k y ≤ prorate r G P (l+k) x k y +
      (sliceError (l+k) ε + fine q k) * cap b m k := by
  have hm (π : Perm ι) : prize r G π (pool G (active π T) k y) ≤
      prize r G π (pane G (active π P) (l+k) x k y) +
        32*(m:ℝ) * ∑ z ∈ descend b k y, mark (lossAt G P (l+k) x k z π) :=
    prize_diff r G π _ _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mark_nn _))
      (transfer_count G ht hy hc π)
  refine (G.unit.mono hm).trans ?_
  rw [avg_add,add_mul,← add_assoc]
  exact add_le_add (compare_prize r G hb.wide he (by omega) hs x y) (h.fail_sum hb _ _ _)

def partHope (G : Network ι V b m) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :=
  ((sites G j x ∩ descend b k y).card:ℝ) * (32*m*seed r)

omit [NeZero r] in
lemma aligned (hy : y ∈ descend b l x)
    (hh : (sites G (l+k) x ∩ descend b k y).Nonempty) :
    partHope r G (l+k) x k y = hope r G k y ∧ sites G k y ⊆ sites G (l+k) x := by
  have he : sites G (l+k) x ∩ descend b k y = sites G k y := branch_eq hy hh
  constructor
  · unfold partHope hope
    rw [he]
  · rw [← he];exact Finset.inter_subset_left

omit [NeZero r] in
lemma partHope_sum (G : Network ι V b m) (l k : ℕ) (x : Point) :
    ∑ y ∈ descend b l x, partHope r G (l+k) x k y = hope r G (l+k) x := by
  let S := sites G (l+k) x
  have he (W : Finset Point) : ((S ∩ W).card:ℝ) * (32*m*seed r) =
      ∑ z ∈ W, (if z ∈ S then (32*m*seed r:ℝ) else 0) := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_comm,
      Finset.sum_const,nsmul_eq_mul]
  unfold partHope hope
  dsimp [S] at he
  simp_rw [he]
  rw [← sum_split,← he,sites,Finset.inter_eq_left.mpr (leaves_in _ _ _ _)]

lemma partHope_total (G : Network ι V b m) (P : Finset ι) {d : ℝ}
    (h : ∀ y ∈ descend b l x, partHope r G (l+k) x k y ≤
      prorate r G P (l+k) x k y + d * cap b m k) :
    hope r G (l+k) x ≤ merit r G P (l+k) x + d * cap b m (l+k) := by
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,partHope_sum,prorate_sum,Finset.sum_const,nsmul_eq_mul,cast_size] at ht
  rw [cap_add,mul_left_comm d]
  exact ht

end Bulk.Flock
