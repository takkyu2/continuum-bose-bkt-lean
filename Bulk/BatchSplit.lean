module

public import Bulk.BatchCut

/-! # Labelling a batch and its complement -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open Bulk.Cubic
variable {m n k N K M B : ℕ} {L r s ν lam p : ℝ}
  {u : Rows n} {v : Fin k → Fin n} {h : Rows k}
  {a : Fin n → Fin 3 → ℤ} {F : Finset (Vertex N)} {J : Edge N → Finset (Fin k)}

lemma labels {S : Finset (Fin k)} (hS : S.Nonempty) :
    ∃ (m l : ℕ) (e : Fin (m+1) ⊕ Fin l ≃ Fin k),
      (∀ i, i ∈ Set.range (partA e) ↔ i ∈ S) ∧
      (∀ i, i ∈ Set.range (partB e) ↔ i ∉ S) := by
  let U := {i : Fin k // i ∈ S}
  let V := {i : Fin k // i ∉ S}
  obtain ⟨m,hm⟩ : ∃ m, Fintype.card U = m+1 := by
    have h : 0 < Fintype.card U := by simpa [U] using Finset.card_pos.mpr hS
    exact ⟨_,(Nat.succ_pred_eq_of_pos h).symm⟩
  let a : Fin (m+1) ≃ U := (Fintype.equivFinOfCardEq hm).symm
  let b := (Fintype.equivFin V).symm
  let e := (Equiv.sumCongr a b).trans (Equiv.sumCompl (· ∈ S))
  refine ⟨m,_,e,fun i => ?_,fun i => ?_⟩
  · constructor
    · rintro ⟨j,rfl⟩; exact (a j).property
    · intro hi
      obtain ⟨j,hj⟩ := a.surjective ⟨i,hi⟩
      exact ⟨j,congrArg Subtype.val hj⟩
  · constructor
    · rintro ⟨j,rfl⟩; exact (b j).property
    · intro hi
      obtain ⟨j,hj⟩ := b.surjective ⟨i,hi⟩
      exact ⟨j,congrArg Subtype.val hj⟩

lemma injA (e : Fin m ⊕ Fin n ≃ Fin k) : Function.Injective (partA e) :=
  e.injective.comp Sum.inl_injective

lemma injB (e : Fin m ⊕ Fin n ≃ Fin k) : Function.Injective (partB e) :=
  e.injective.comp Sum.inr_injective

lemma neAB (e : Fin m ⊕ Fin n ≃ Fin k) (i j) : partA e i ≠ partB e j :=
  fun h => Sum.inl_ne_inr (e.injective h)

lemma Reserve.split [NeZero N] {D : ℕ} (hR : Reserve s ν lam u a F v (B+D) J) (hB : 1 ≤ B)
    (hF : F ≠ Finset.univ) :
    ∃ (m l : ℕ) (e : Fin (m+1) ⊕ Fin l ≃ Fin k), ∃ Q R,
      Reserve s ν lam u a F (v ∘ partA e) B Q ∧ Reserve s ν lam u a F (v ∘ partB e) D R := by
  obtain ⟨S,hS,hs⟩ := hR.cut hB hF
  obtain ⟨m,l,e,he,he'⟩ := labels hS
  obtain ⟨Q,hQ⟩ := hR.pull (injA e) (fun d => J d ∩ S)
    (fun d i => by rw [he,Finset.mem_inter]) (fun d => (hs d).1)
  obtain ⟨R,hR'⟩ := hR.pull (injB e) (fun d => J d \ S)
    (fun d i => by rw [he',Finset.mem_sdiff]) (fun d => (hs d).2)
  exact ⟨m,l,e,Q,R,hQ,hR'⟩

end Bulk.Batch
