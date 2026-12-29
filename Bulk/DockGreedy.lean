module

public import Bulk.PierBound

/-! # Extracting disjoint arcs by discarding at most two trails per choice -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dock
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Mast Wire Sail Classical
open BoseGas2D.Gas (orbit)
variable {P : Vec Space n} {π : Perm (Fin n)} {F : Space → Space → Prop}
open Pier Tide Fen Rush Reed Pond
variable {S U : Finset (Fin n)} {i l' : Fin n} {R₀ : ℝ}

def block (π : Perm (Fin n)) (k : ℕ) (i : Fin n) :=
  insert i (trail π k i ∪ (range k).image fun r => (π^(r+1))⁻¹ i)

lemma block_card (π : Perm (Fin n)) (k : ℕ) (i : Fin n) :
    (block π k i).card ≤ 2*k+1 := by
  unfold block trail
  apply (card_insert_le _ _).trans
  refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (card_range _).le) (card_image_le.trans (card_range _).le)

lemma greedy (hs : ∀ i ∈ S, k < (orbit π i).card) :
    ∃ U ⊆ S, S.card ≤ (2*k+1)*U.card ∧ ∀ i ∈ U, Start π k U i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|⟨i,hi⟩
    · exact ⟨∅,by simp [he]⟩
    let D := block π k i
    have hd : i ∈ D := mem_insert_self _ _
    have ht : S \ D ⊂ S := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e hi)).2 hd⟩
    obtain ⟨U,hu,hc,hp⟩ := ih (S \ D) ht (fun j hj => hs j (ht.1 hj))
    have hi' : i ∉ U := fun h => (mem_sdiff.mp (hu h)).2 hd
    refine ⟨insert i U,insert_subset hi (hu.trans ht.1),?_,?_⟩
    · rw [card_insert_of_notMem hi',mul_add,mul_one]
      have he := card_le_card (show S ⊆ (S \ D) ∪ D from fun a ha => by
        by_cases h : a ∈ D <;>simp [ha,h])
      exact he.trans ((card_union_le _ _).trans (Nat.add_le_add hc (block_card _ _ _)))
    intro j hj
    refine ⟨hj,?_⟩
    intro r hr hr' h
    rcases mem_insert.mp hj with rfl|hj
    · rcases mem_insert.mp h with he|he
      · exact (not_le.mpr (hs _ hi)) ((short_of_return hr he).trans hr')
      exact (mem_sdiff.mp (hu he)).2 (mem_insert_of_mem
        (mem_union_left _ (on_trail.mpr ⟨r,hr,hr',rfl⟩)))
    rcases mem_insert.mp h with he|he
    · apply (mem_sdiff.mp (hu hj)).2
      refine mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨r-1,mem_range.mpr (by omega),?_⟩))
      rw [Nat.sub_add_cancel hr,← he]
      exact (π^r).symm_apply_apply _
    exact (hp j hj).2 r hr hr' he

end Bulk.Dock
