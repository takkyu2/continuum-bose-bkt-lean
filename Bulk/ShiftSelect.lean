module

public import Bulk.ShiftAxis
public import Bulk.ShiftThree

/-! # Select disjoint stacks for the three exact shifts -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate
open BoseGas2D.Gas.Phase

open Bulk.Vector Bulk.Cubic Bulk.Layers
variable {n M : ℕ} [NeZero n] {z : Space} {m : Mask n}

def supportedAxis (M : ℕ) (z : Space) (m : Mask n) (a : Fin 3) :=
  supported (view a) {s | ¬ Hits M (pole z a) s} m

def ready (M : ℕ) (z : Space) (m : Mask n) := ∀ a, supportedAxis M z m a

lemma find_stacks (h : ready M z m) :
    ∃ S : Fin 3 → Finset (Layer n), (∀ a, (S a).card = n/2) ∧
      ∀ a, ∀ i ∈ S a, Pairs (entry (M:=M) z m i) (stepAt n z a) := by
  have hs (a : Fin 3) : ∃ I : Finset (Layer n), I.card = n/2 ∧
      ∀ i ∈ I, Pairs (entry (M:=M) z m i) (stepAt n z a) := by
    have ht := h a
    unfold supportedAxis supported at ht
    obtain ⟨I,hI,hc⟩ := exists_subset_card_eq ht
    refine ⟨I.image (layer a),?_,?_⟩
    · rw [card_image_of_injective _ (show Function.Injective (layer (n:=n) a)
        from fun _ _ he => congrArg Prod.snd he),hc]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hi' := hI hj
    simp only [mem_filter,Set.mem_ofPred_eq,not_not] at hi'
    exact axis_pairs _ _ hi'.2
  choose S hS hQ using hs
  exact ⟨S,hS,hQ⟩

lemma triple {X : Type} [DecidableEq X] {k : ℕ}
    (S : Fin 3 → Finset X) (hs : ∀ i, 3*k ≤ (S i).card) :
    ∃ T : Fin 3 → Finset X, Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (∀ i, T i ⊆ S i) ∧ ∀ i, (T i).card = k := by
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show k ≤ (S 0).card by have := hs 0;omega)
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (show k ≤ (S 1 \ A).card by
    have := hs 1
    have := card_sdiff_add_card_inter (S 1) A
    have : (S 1 ∩ A).card ≤ A.card := card_le_card inter_subset_right
    omega)
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq (show k ≤ (S 2 \ (A ∪ B)).card by
    have := hs 2
    have := card_sdiff_add_card_inter (S 2) (A ∪ B)
    have := card_union_le A B
    have : (S 2 ∩ (A ∪ B)).card ≤ (A ∪ B).card := card_le_card inter_subset_right
    omega)
  have h1 := hB.trans sdiff_subset
  have h2 := hC.trans sdiff_subset
  have d1 : Disjoint A B := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hB hi')).2 hi
  have d2 : Disjoint A C := disjoint_left.mpr fun i hi hi' =>
    (mem_sdiff.mp (hC hi')).2 (mem_union_left _ hi)
  have d3 : Disjoint B C := disjoint_left.mpr fun i hi hi' =>
    (mem_sdiff.mp (hC hi')).2 (mem_union_right _ hi)
  refine ⟨![A,B,C],?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact d1 | exact d1.symm | exact d2 | exact d2.symm | exact d3 | exact d3.symm | exact (hij rfl).elim
  · intro i;fin_cases i
    · exact hA
    · exact h1
    · exact h2
  · intro i;fin_cases i
    · exact ha
    · exact hb
    · exact hc

end Bulk.RelayShift
