module

public import Bulk.BlockSpaced

/-! # Binary selections of surviving and failed leaves -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



variable {b j : ℕ} {M : Mask} {x y : Point} {F : Point → Prop}

def choices (b : ℕ) : ℕ → Point → Finset (Finset Point)
  | 0, x => {{x}}
  | j+1, x => ((Node b x) ×ˢ (Node b x)).biUnion fun y =>
      ((choices b j y.1) ×ˢ (choices b j y.2)).image (fun p => p.1 ∪ p.2)

lemma choices_card (b j : ℕ) (x : Point) :
    (choices b j x).card ≤ (b^6)^(2^j-1) := by
  induction j generalizing x with
  | zero => simp [choices]
  | succ j ih =>
    rw [choices]
    refine (Finset.card_biUnion_le).trans (le_trans
      (Finset.sum_le_sum (g := fun _ => (b^6)^(2^j-1)*(b^6)^(2^j-1)) ?_) ?_)
    · intro y _
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (ih y.1) (ih y.2)
    · rw [Finset.sum_const,smul_eq_mul,Finset.card_product,node_card,← pow_add]
      change b^6 * _ ≤ _
      rw [← pow_add,← pow_succ']
      have he : (2^j-1)+(2^j-1)+1 = 2^(j+1)-1 := by
        rw [pow_succ]
        have : 0 < 2^j := by positivity
        omega
      exact le_of_eq (by rw [he])

def Sample (b j : ℕ) (x : Point) (S : Finset Point) : Prop :=
  S ∈ choices b j x ∧ Spaced b S ∧ S.card = 2^j ∧ S ⊆ descend b j x

lemma sample_zero (b : ℕ) (x : Point) : Sample b 0 x {x} :=
  ⟨by simp [choices],spaced_single _ _,by simp,by simp⟩

lemma Sample.next {S T : Finset Point} {z : Point} (hs : Sample b j y S)
    (ht : Sample b j z T) (hy : y ∈ Node b x) (hz : z ∈ Node b x) (h : y ≠ z) :
    Sample b (j+1) x (S ∪ T) := by
  refine ⟨?_,hs.2.1.join ht.2.1 hs.2.2.2 ht.2.2.2 h hs.2.2.1.le ht.2.2.1.le,?_,?_⟩
  · rw [choices]
    exact Finset.mem_biUnion.mpr ⟨(y,z),Finset.mem_product.mpr ⟨hy,hz⟩,
      Finset.mem_image.mpr ⟨(S,T),Finset.mem_product.mpr ⟨hs.1,ht.1⟩,rfl⟩⟩
  · rw [Finset.card_union_of_disjoint (Disjoint.mono hs.2.2.2 ht.2.2.2
      (descend_disjoint b j h)),hs.2.2.1,ht.2.2.1,pow_succ,mul_two]
  · exact Finset.union_subset (fun _ h' => node_trans hy (hs.2.2.2 h'))
      (fun _ h' => node_trans hz (ht.2.2.2 h'))

lemma leaf_union {S T : Finset Point} {z : Point} (hx : M (j+1) x)
    (hy : y ∈ Node b x) (hz : z ∈ Node b x)
    (hs : S ⊆ leaves b M j y) (ht : T ⊆ leaves b M j z) :
    S ∪ T ⊆ leaves b M (j+1) x := by
  rw [leaves_on b hx]
  exact Finset.union_subset (fun _ h => Finset.mem_biUnion.mpr ⟨y,hy,hs h⟩)
    (fun _ h => Finset.mem_biUnion.mpr ⟨z,hz,ht h⟩)

end Bulk.Block
