module

public import Bulk.FlockRank
public import Bulk.NetPlan

/-! # A fixed list of r cycles tested against successive disjoint batches of r labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Block Wire Net Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {r : ℕ} [NeZero r] {π : Perm ι}
    {I H : Fin r → ι} {S T R : Finset ι}

variable {s : ℕ} {w : Perm ι → ℝ}

omit [Fintype ι] in
lemma count_many (π : Perm ι) (T : Finset ι) (I : Fin r → ι)
    (H : Fin s → Fin r → ι) (hf : ∀ j, Function.Injective (fun k => H k j))
    (ht : ∀ k j, H k j ∈ T) :
    ∑ k, mark (pairs I (H k) π) ≤ score π T I := by
  let j := least π T I
  have hh : Finset.univ.image (fun k => H k j) ⊆ T :=
    Finset.image_subset_iff.mpr fun k _ => ht k j
  change _ ≤ ∑ i ∈ T, ballot π I j i
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hh
    (fun i _ _ => (ballot_mem π I j i).1))
  rw [Finset.sum_image (hf j).injOn]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : pairs I (H k) π
  · rw [mark_true h,ballot,ite_eq_left h.1,hit,mark_true (h.2 j)]
  rw [mark_false h]
  exact (ballot_mem _ _ _ _).1

lemma stock (G : Network ι V b m) {z : Point} (hz : G.primary 0 z)
    (hr : r ≤ m) (hs : r*s ≤ m) :
    s * odds r ≤ avg G.weight (fun π => prize r G π (Finset.univ.image (G.label z))) := by
  let a (i : Fin r) : Slot m := (0,⟨i.val,by have := i.isLt;omega⟩)
  let c (k : Fin s) (i : Fin r) : Slot m :=
    (1,⟨(finProdFinEquiv (i,k)).val,by have := (finProdFinEquiv (i,k)).isLt;omega⟩)
  have hf : Function.Injective (G.label z) := fun i j h => (G.inj _ hz _ hz _ _ h).2
  have he {i j : Fin r} {k l : Fin s} (h : c k i = c l j) : (i,k) = (j,l) := by
    apply finProdFinEquiv.injective
    exact Fin.ext (congrArg (fun x : Slot m => x.2.val) h)
  let I i := G.label z (a i)
  let H k i := G.label z (c k i)
  have h1 (k : Fin s) : odds r ≤ chance G.weight (pairs I (H k)) := by
    let d := fun t : Twins r => G.label z (if t.2 then c k t.1 else a t.1)
    refine pairing G.uniform G.unit d ?_ (fun i j =>
      (G.source z hz _).trans (G.source z hz _).symm) (fun _ => rfl) (fun _ => rfl)
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have h' := hf h
    cases x <;> cases y <;> simp only [Bool.false_eq_true,↓reduceIte] at h'
    · have e : i = j := Fin.ext (congrArg (fun x : Slot m => x.2.val) h')
      rw [e]
    · exact False.elim ((by decide : (0 : Fin 8) ≠ 1) (congrArg Prod.fst h'))
    · exact False.elim ((by decide : (1 : Fin 8) ≠ 0) (congrArg Prod.fst h'))
    · exact congrArg (fun t => (t,true)) (congrArg Prod.fst (he h'))
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun k _ => h1 k
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at h2
  unfold chance at h2
  rw [← avg_sum _ _ (fun k π => mark (pairs I (H k) π))] at h2
  refine h2.trans (G.unit.mono fun π => le_trans ?_ (prize_ge G π _ I))
  exact count_many π _ I H (fun j _ _ h => congrArg Prod.snd (he (hf h)))
    (fun k i => Finset.mem_image_of_mem _ (Finset.mem_univ (c k i)))

end Bulk.Flock
