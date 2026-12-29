module

public import Bulk.BlockNode

/-! # Decomposing a cubic region into disjoint integer boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



variable {b j k : ℕ} {x y z : Point}

lemma descend_add (b j k : ℕ) (x : Point) :
    descend b (j+k) x = (descend b j x).biUnion (descend b k) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add,descend_succ,descend_succ]
    ext y
    simp only [Finset.mem_biUnion,ih]
    constructor
    · rintro ⟨p,hp,q,hq,h⟩
      exact ⟨q,⟨p,hp,hq⟩,h⟩
    · rintro ⟨q,⟨p,hp,hq⟩,h⟩
      exact ⟨p,hp,q,hq,h⟩

lemma descend_trans (hy : y ∈ descend b j x) (hz : z ∈ descend b k y) :
    z ∈ descend b (j+k) x := by
  rw [descend_add]
  exact Finset.mem_biUnion.mpr ⟨y,hy,hz⟩

lemma node_trans (hy : y ∈ Node b x) (hz : z ∈ descend b j y) :
    z ∈ descend b (j+1) x :=
  Finset.mem_biUnion.mpr ⟨y,hy,hz⟩

lemma descend_in (hy : y ∈ descend b j x) (k : ℕ) :
    descend b k y ⊆ descend b (j+k) x := fun _ hz => descend_trans hy hz

lemma sum_split {M : Type*} [AddCommMonoid M] (b j k : ℕ) (x : Point) (f : Point → M) :
    (∑ z ∈ descend b (j+k) x, f z) = ∑ y ∈ descend b j x, ∑ z ∈ descend b k y, f z := by
  rw [descend_add, Finset.sum_biUnion (fun _ _ _ _ h => descend_disjoint b k h)]

lemma sum_node {M : Type*} [AddCommMonoid M] (b j : ℕ) (x : Point) (f : Point → M) :
    (∑ z ∈ descend b (j+1) x, f z) = ∑ y ∈ Node b x, ∑ z ∈ descend b j y, f z := by
  rw [descend_succ, Finset.sum_biUnion (fun _ _ _ _ h => descend_disjoint b j h)]

lemma node_sum {M : Type*} [AddCommMonoid M] (b : ℕ) (x : Point) (f : Point → M) :
    (∑ y ∈ Node b x, f y) = ∑ i : Cell b, f (child x i) := by
  rw [Node,Finset.sum_image (child_inj x).injOn]

@[simp] lemma descend_card (b j : ℕ) (x : Point) :
    (descend b j x).card = (b^3)^j := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [descend_succ,Finset.card_biUnion (fun _ _ _ _ h => descend_disjoint b j h)]
    simp [ih,pow_succ,mul_comm]

lemma descend_bound (h : y ∈ descend b j x) :
    y.1 < b^j*(x.1+1) ∧ y.2.1 < b^j*(x.2.1+1) ∧ y.2.2 < b^j*(x.2.2+1) := by
  induction j generalizing x with
  | zero => simp at h; simp [h]
  | succ j ih =>
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1,h2,h3⟩ := ih ht
    have he (l : ℕ) (t : Fin b) : b^j * (b*l+t.val+1) ≤ b^(j+1) * (l+1) := by
      rw [pow_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ (by rw [Nat.mul_succ];omega)
    exact ⟨h1.trans_le (he _ _),h2.trans_le (he _ _),h3.trans_le (he _ _)⟩

end Bulk.Block
