module

public import Bulk.NetReserve

/-! # Counts and capacity for whole boxes and observation windows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


def cap (b m k : ℕ) : ℝ := 32 * m * vol b k

def room (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :=
  retained G R j x ∩ descend b k y

def pane (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :=
  wires G R (room G R j x k y)

def pool (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) :=
  wires G R (retained G R j x)

lemma cap_pos (hb : 0 < b) (hm : 0 < m) (j : ℕ) : 0 < cap b m j :=
  mul_pos (by positivity) (size_pos hb _)

lemma Network.cap (G : Network ι V b m) (hb : 0 < b) (j : ℕ) : 0 < Net.cap b m j :=
  cap_pos hb G.pos j

lemma cap_add (b m j k : ℕ) : cap b m (j+k) = vol b j * cap b m k := by
  rw [cap,cap,size_add];ring

lemma cap_zero (b m : ℕ) : cap b m 0 = 32*m := by simp [cap]

lemma room_mem {z : Point} : z ∈ room G R j x k y ↔ z ∈ retained G R j x ∧ z ∈ descend b k y :=
  Finset.mem_inter

lemma room_good {z : Point} (hz : z ∈ room G R j x k y) : G.primary 0 z :=
  kept_primary (room_mem.mp hz).1

lemma room_card (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :
    ((room G R j x k y).card:ℝ) ≤ vol b k := by
  rw [← cast_size b k y]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

lemma pane_card (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :
    ((pane G R j x k y).card:ℝ) ≤ cap b m k := by
  refine (Nat.cast_le.mpr (Finset.card_le_card
    (show pane G R j x k y ⊆ labels G (room G R j x k y) from Finset.inter_subset_left))).trans ?_
  rw [labels_card (fun _ h => room_good h),cap]
  push_cast
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (room_card G R _ _ _ _) (by positivity)

@[simp] lemma full_room (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) :
    room G R j x j x = retained G R j x :=
  Finset.inter_eq_left.mpr (leaves_in _ _ _ _)

@[simp] lemma full_pane (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) :
    pane G R j x j x = pool G R j x := by simp [pane,pool]

lemma pool_card (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) :
    ((pool G R j x).card:ℝ) ≤ cap b m j := by simpa using pane_card G R j x j x

lemma pane_sub (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :
    pane G R j x k y ⊆ pool G R j x :=
  Finset.inter_subset_inter (labels_mono _ Finset.inter_subset_left) (Finset.Subset.refl _)

lemma pane_mono (G : Network ι V b m) (h : R ⊆ T) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :
    pane G R j x k y ⊆ pane G T j x k y :=
  Finset.inter_subset_inter (labels_mono _ (Finset.inter_subset_inter
    (retained_mono G h j x) (Finset.Subset.refl _))) h

lemma pool_mono (G : Network ι V b m) (h : R ⊆ T) (j : ℕ) (x : Point) :
    pool G R j x ⊆ pool G T j x := Finset.inter_subset_inter (labels_mono _ (retained_mono G h j x)) h

end Bulk.Net
