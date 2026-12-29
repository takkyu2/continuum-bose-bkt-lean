module

public import Bulk.NetLift

/-! # Distributing the target lower bound over the primary tree -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {l K : ℕ} {ε : ℝ}

lemma transfer (h : Rare G (sites G (l+k) x) p P) (hb : Budget b m a p q K)
    (he : 0 ≤ ε) (hs : Scale b m a P.card k ε) (ht : T ⊆ P)
    (hy : y ∈ descend b l x) (hc : sites G k y ⊆ sites G (l+k) x) :
    value G T k y ≤ quota G P (l+k) x k y +
      (sliceError (l+k) ε + fine q k) * cap b m k := by
  have hm (π : Perm ι) : peak G π (pool G (active π T) k y) ≤
      peak G π (pane G (active π P) (l+k) x k y) +
        32*(m:ℝ) * ∑ z ∈ descend b k y, mark (lossAt G P (l+k) x k z π) :=
    (transfer_count G ht hy hc π _).trans (add_le_add (peak_ge _ _ _ _) le_rfl)
  refine (G.unit.mono hm).trans ?_
  rw [avg_add,add_mul,← add_assoc]
  exact add_le_add (compare_peak G hb.wide he (by omega) hs x y) (h.fail_sum hb _ _ _)

def piece (G : Network ι V b m) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :=
  ((sites G j x ∩ descend b k y).card:ℝ) * (32*m/4)

lemma linked (hy : y ∈ descend b l x)
    (hh : (sites G (l+k) x ∩ descend b k y).Nonempty) :
    piece G (l+k) x k y = potential G k y ∧ sites G k y ⊆ sites G (l+k) x := by
  have he : sites G (l+k) x ∩ descend b k y = sites G k y := branch_eq hy hh
  constructor
  · unfold piece potential
    rw [he]
  · rw [← he];exact Finset.inter_subset_left

lemma piece_sum (G : Network ι V b m) (l k : ℕ) (x : Point) :
    ∑ y ∈ descend b l x, piece G (l+k) x k y = potential G (l+k) x := by
  let S := sites G (l+k) x
  have he (W : Finset Point) : ((S ∩ W).card:ℝ) * (32*m/4) =
      ∑ z ∈ W, (if z ∈ S then (32*m/4:ℝ) else 0) := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_comm,
      Finset.sum_const,nsmul_eq_mul]
  unfold piece potential
  dsimp [S] at he
  simp_rw [he]
  rw [← sum_split,← he,sites,Finset.inter_eq_left.mpr (leaves_in _ _ _ _)]

lemma piece_total (G : Network ι V b m) (P : Finset ι) {d : ℝ}
    (h : ∀ y ∈ descend b l x, piece G (l+k) x k y ≤
      quota G P (l+k) x k y + d * cap b m k) :
    potential G (l+k) x ≤ value G P (l+k) x + d * cap b m (l+k) := by
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,piece_sum,quota_sum,Finset.sum_const,nsmul_eq_mul,cast_size] at ht
  rw [cap_add,mul_left_comm d]
  exact ht

end Bulk.Net
