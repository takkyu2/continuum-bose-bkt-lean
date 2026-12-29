module

public import Bulk.BatchReserve
public import Bulk.BatchSeparate

/-! # Take a fixed number of rows on every unflagged edge -/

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

lemma Reserve.cut [NeZero N] {D : ℕ} (hR : Reserve s ν lam u a F v (B+D) J) (hB : 1 ≤ B)
    (hF : F ≠ Finset.univ) :
    ∃ S : Finset (Fin k), S.Nonempty ∧ ∀ e,
      (J e ∩ S).card = (if e.1 ∈ F then 0 else B) ∧
      (J e \ S).card = (if e.1 ∈ F then 0 else D) := by
  have h (e) : (if e.1 ∈ F then 0 else B) ≤ (J e).card := by
    rw [hR.size e]
    split <;>omega
  choose I hI hc using fun e => Finset.exists_subset_card_eq (h e)
  let S := Finset.univ.biUnion I
  have hs (e) : I e ⊆ S :=
    fun i hi => Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,hi⟩
  refine ⟨S,?_,fun e => ?_⟩
  · obtain ⟨x,hx⟩ : ∃ x, x ∉ F := by
      by_contra! ht
      exact hF (Finset.eq_univ_of_forall ht)
    let d : Edge N := (x,.east)
    have hd : (I d).card = B := by rw [hc,ite_eq_right (show d.1 ∉ F from hx)]
    exact (Finset.card_pos.mp (by omega : 0 < (I d).card)).mono (hs d)
  have he : J e ∩ S = I e := by
    apply Finset.Subset.antisymm _ (Finset.subset_inter (hI _) (hs _))
    intro i hi
    obtain ⟨hj,hs'⟩ := Finset.mem_inter.mp hi
    obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hs'
    rcases eq_or_ne e d with rfl|hne
    · exact hd
    exact (Finset.disjoint_left.mp (hR.disjoint _ _ hne) hj (hI _ hd)).elim
  have ha := Finset.card_sdiff_add_card_inter (J e) S
  rw [he,hc,hR.size] at ha
  rw [he,hc]
  split_ifs at ha ⊢ <;>omega

lemma Reserve.pull (hR : Reserve s ν lam u a F v B J)
    {D : ℕ} {t : Fin m → Fin k} (ht : Function.Injective t)
    (I : Edge N → Finset (Fin k)) (hI : ∀ e i, i ∈ I e ↔ i ∈ J e ∧ i ∈ Set.range t)
    (hc : ∀ e, (I e).card = if e.1 ∈ F then 0 else D) :
    ∃ Q, Reserve s ν lam u a F (v ∘ t) D Q := by
  let Q := fun e => Finset.univ.filter (fun i => t i ∈ J e)
  have hq (e) (i) : i ∈ Q e ↔ t i ∈ J e := by simp [Q]
  refine ⟨Q,⟨fun e e' h => Finset.disjoint_left.mpr (fun i hi hi' =>
    Finset.disjoint_left.mp (hR.disjoint _ _ h) ((hq e i).mp hi) ((hq e' i).mp hi')),
    fun e => ?_,fun e i hi => hR.anchor e _ ((hq e i).mp hi),
    fun e i hi => hR.lower e _ ((hq e i).mp hi)⟩⟩
  rw [← hc]
  refine Finset.card_bij (fun i _ => t i) (fun i hi =>
    (hI _ _).mpr ⟨(hq e i).mp hi,i,rfl⟩) (fun _ _ _ _ he => ht he) ?_
  intro i hi
  obtain ⟨hj,j,rfl⟩ := (hI _ _).mp hi
  exact ⟨j,(hq e _).mpr hj,rfl⟩

end Bulk.Batch
