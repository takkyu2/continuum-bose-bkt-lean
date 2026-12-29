module

public import Bulk.BlockTail

/-! # Restricting and extending the surviving tree across an ancestor path -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



variable {b l j k : ℕ} {M : Mask} {x y z : Point}
    {Ω : Type*} {F : Ω → Point → Prop} {S : Finset Point}

lemma branch_in (hy : y ∈ descend b l x) (hz : z ∈ descend b k y)
    (h : z ∈ leaves b M (l+k) x) :
    leaves b M k y ⊆ leaves b M (l+k) x := by
  induction l generalizing x with
  | zero => simp at hy;subst x;simp
  | succ l ih =>
    rw [Nat.succ_add] at h ⊢
    have hx := leaves_mem h
    rw [leaves_on b hx] at h
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q,hq,hu⟩ := Finset.mem_biUnion.mp hy
    have he := descend_unique (leaves_in _ _ _ _ ht) (descend_trans hu hz)
    subst p
    exact (ih hu ht).trans (leaf_down hx hq)

lemma branch_eq (hy : y ∈ descend b l x)
    (h : (leaves b M (l+k) x ∩ descend b k y).Nonempty) :
    leaves b M (l+k) x ∩ descend b k y = leaves b M k y := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hz
  exact Finset.Subset.antisymm
    (fun _ he => descend_restrict hy (Finset.mem_inter.mp he).2 (Finset.mem_inter.mp he).1)
    (Finset.subset_inter (branch_in hy h2 h1) (leaves_in _ _ _ _))

lemma extend_or_fail (ω : Ω) (hy : y ∈ descend b l x) (hm : z ∈ leaves b M (l+k) x)
    (hs : leaves b M (l+k) x ⊆ S)
    (h0 : z ∈ leaves b (prune b M (F ω)) k y)
    (hn : z ∉ leaves b (prune b M (F ω)) (l+k) x) :
    FailAbove b M F S (l+k) k z ω := by
  induction l generalizing x with
  | zero => simp at hy; subst x; simp [h0] at hn
  | succ l ih =>
    rw [Nat.succ_add] at hm hs hn ⊢
    have hx := leaves_mem hm
    by_cases he : prune b M (F ω) (l+k+1) x
    · rw [leaves_on b hx] at hm
      obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨q,hq,hu⟩ := Finset.mem_biUnion.mp hy
      have h' := descend_unique (leaves_in _ _ _ _ ht)
        (descend_trans hu (leaves_in _ _ _ _ h0))
      subst p
      obtain ⟨i,hi,h⟩ := ih hu ht ((leaf_down hx hq).trans hs) (mt (fun h => leaf_down he hq h) hn)
      obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
      exact ⟨i,Finset.mem_Icc.mpr ⟨hi1,hi2.trans (Nat.le_succ _)⟩,h⟩
    · exact ⟨_,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,x,leaves_in _ _ _ _ hm,hs,hx,he⟩

lemma intersect_branch {i : ℕ} {u : Point} (hk : i ≤ j)
    (hz : z ∈ descend b i u) (hm : z ∈ leaves b M j x) :
    z ∈ leaves b M i u ∧ leaves b M i u ⊆ leaves b M j x := by
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le hk
  rw [e, add_comm] at hm ⊢
  have hh := leaves_in _ _ _ _ hm
  rw [descend_add] at hh
  obtain ⟨y,hy,he⟩ := Finset.mem_biUnion.mp hh
  have := descend_unique he hz
  subst y
  exact ⟨descend_restrict hy hz hm,branch_in hy hz hm⟩

end Bulk.Block
