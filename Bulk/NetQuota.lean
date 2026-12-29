module

public import Bulk.NetPeak

/-! # The expected local peak is bounded by a share of global mass -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {ε : ℝ}

def value (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) :=
  avg G.weight fun π => peak G π (pool G (active π P) j x)

def quota (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :=
  avg G.weight fun π => share G π (pool G (active π P) j x) *
    (pane G (active π P) j x k y).card

lemma value_nn (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) :
    0 ≤ value G P j x := G.unit.nonneg fun _ => peak_nn _ _ _

lemma quota_nn (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :
    0 ≤ quota G P j x k y :=
  G.unit.nonneg fun _ => mul_nonneg (share_nn _ _ _) (Nat.cast_nonneg _)

lemma compare_peak (G : Network ι V b m) (hb : Wide b a) (he : 0 ≤ ε) (hk : k ≤ j)
    (hs : Scale b m a P.card k ε) (x y : Point) :
    avg G.weight (fun π => peak G π (pane G (active π P) j x k y)) ≤
      quota G P j x k y + sliceError j ε * cap b m k := by
  let t := fun π => winner G π (pane G (active π P) j x k y)
  refine (compare G hb he hk hs (hit_test t) x y).trans (add_le_add ?_ le_rfl)
  refine G.unit.mono fun π => ?_
  let U := pane G (active π P) j x k y
  let H := pool G (active π P) j x
  change U.card / (H.card:ℝ) * count π H (t π) ≤ share G π H * U.card
  exact (mul_le_mul_of_nonneg_left (peak_ge G π H _) (by positivity)).trans
    (le_of_eq (by unfold share; ring))

lemma pane_debit (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point)
    (k : ℕ) (y : Point) (u : ι → ℝ) :
    ∑ z ∈ descend b k y, (if z ∈ retained G R j x then debit G R u z else 0) =
      ∑ i ∈ pane G R j x k y, u i := by
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_comm]
  exact debit_sum (fun _ h => room_good (G := G) (R := R) (j := j) (x := x) (k := k) (y := y) h) R u

lemma pane_split (G : Network ι V b m) (R : Finset ι) (j l k : ℕ)
    (x y : Point) (u : ι → ℝ) :
    (∑ z ∈ descend b l y, ∑ i ∈ pane G R j x k z, u i) =
      ∑ i ∈ pane G R j x (l+k) y, u i := by
  simp_rw [← pane_debit]
  rw [sum_split]

lemma split_card (G : Network ι V b m) (R : Finset ι) (j l k : ℕ) (x y : Point) :
    ∑ z ∈ descend b l y, ((pane G R j x k z).card:ℝ) =
      (pane G R j x (l+k) y).card := by
  simpa using pane_split G R j l k x y (fun _ => 1)

lemma quota_sum (G : Network ι V b m) (P : Finset ι) (l k : ℕ) (x : Point) :
    (∑ y ∈ descend b l x, quota G P (l+k) x k y) = value G P (l+k) x := by
  rw [value,show (∑ y ∈ descend b l x, quota G P (l+k) x k y) = avg G.weight (fun π =>
    ∑ y ∈ descend b l x, share G π (pool G (active π P) (l+k) x) *
      (pane G (active π P) (l+k) x k y).card) from (avg_sum _ _ _).symm]
  simp only [← Finset.mul_sum,split_card,full_pane,share_mul]

end Bulk.Net
