module

public import Bulk.BlockBetween
public import Bulk.BlockDescend

/-! # Thinning a tree of cubes and retaining the surviving leaves -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open Classical

abbrev Mask := ℕ → Point → Prop

def row (b : ℕ) (M : Mask) (j : ℕ) (x : Point) : Finset (Cell b) :=
  Finset.univ.filter fun i => M j (child x i)

def Thick (b : ℕ) (M : Mask) :=
  ∀ j x, M (j+1) x → Solid (row b M j x)

def leaves (b : ℕ) (M : Mask) : ℕ → Point → Finset Point
  | 0, x => if M 0 x then {x} else ∅
  | j+1, x => if M (j+1) x then (Node b x).biUnion (leaves b M j) else ∅

variable {b j k : ℕ} {x y z : Point} {M N : Mask}

@[simp] lemma mem_row {i : Cell b} :
    i ∈ row b M j x ↔ M j (child x i) := by simp [row]

@[simp] lemma leaves_zero (b : ℕ) (M : Mask) (x : Point) :
    leaves b M 0 x = if M 0 x then {x} else ∅ := rfl

lemma leaves_off (b : ℕ) (h : ¬ M j x) : leaves b M j x = ∅ := by cases j <;> simp [leaves,h]

lemma leaves_on (b : ℕ) (h : M (j+1) x) :
    leaves b M (j+1) x = (Node b x).biUnion (leaves b M j) := by
  simp only [leaves,ite_eq_left h]

lemma leaves_mem (h : z ∈ leaves b M j x) : M j x := by
  by_contra hn
  simp [leaves_off b hn] at h

lemma leaves_in (b : ℕ) (M : Mask) (j : ℕ) (x : Point) :
    leaves b M j x ⊆ descend b j x := by
  induction j generalizing x with
  | zero => by_cases h : M 0 x <;> simp [h]
  | succ j ih =>
    intro z hz
    rw [leaves_on b (leaves_mem hz)] at hz
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp hz
    exact node_trans hp (ih _ ht)

lemma leaf_good (h : z ∈ leaves b M j x) : M 0 z := by
  induction j generalizing x with
  | zero =>
    have h' := leaves_mem h
    simp [h'] at h
    exact h ▸ h'
  | succ j ih =>
    rw [leaves_on b (leaves_mem h)] at h
    obtain ⟨_,_,ht⟩ := Finset.mem_biUnion.mp h
    exact ih ht

lemma leaves_mono (h : ∀ j x, M j x → N j x) (b j : ℕ) (x : Point) :
    leaves b M j x ⊆ leaves b N j x := by
  induction j generalizing x with
  | zero =>
    by_cases hx : M 0 x
    · simp [hx,h _ _ hx]
    · simp [hx]
  | succ j ih =>
    intro z hz
    have hx := leaves_mem hz
    rw [leaves_on b hx] at hz
    rw [leaves_on b (h _ _ hx)]
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨p,hp,ih _ ht⟩

lemma leaves_disjoint (b : ℕ) (M : Mask) (j : ℕ) {x y : Point} (h : x ≠ y) :
    Disjoint (leaves b M j x) (leaves b M j y) :=
  Disjoint.mono (leaves_in _ _ _ _) (leaves_in _ _ _ _) (descend_disjoint b j h)

lemma leaf_sum {A : Type*} [AddCommMonoid A] (b : ℕ)
    (h : M (j+1) x) (f : Point → A) :
    (∑ z ∈ leaves b M (j+1) x, f z) = ∑ y ∈ Node b x, ∑ z ∈ leaves b M j y, f z := by
  rw [leaves_on b h,Finset.sum_biUnion (fun _ _ _ _ hh => leaves_disjoint b M j hh)]

lemma descend_restrict (hy : y ∈ descend b j x) (hz : z ∈ descend b k y)
    (h : z ∈ leaves b M (j+k) x) : z ∈ leaves b M k y := by
  induction j generalizing x with
  | zero => simp at hy; subst x; simpa using h
  | succ j ih =>
    rw [Nat.succ_add] at h
    rw [leaves_on b (leaves_mem h)] at h
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q,hq,hu⟩ := Finset.mem_biUnion.mp hy
    have he := descend_unique (leaves_in _ _ _ _ ht) (descend_trans hu hz)
    exact ih (he ▸ hu) ht

end Bulk.Block
