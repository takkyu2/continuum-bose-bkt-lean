module

public import Bulk.RoadStrong

/-! # Pointwise losses when no site has enough strong starts -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Road
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open Cove Porch Sail Basin Quay
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
variable {π : Perm (Fin n)} {i w' : Fin n} {N : ℝ}
open Gate Wire
variable {F : Fin n → Space} {I W : Finset (Fin n)} {P : Finset (Fin m)} {o : Space}


def Few (L h R r s H b D M : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n))
    (Y : Paths n j) (W : Finset (Fin n)) :=
  ∀ l, ((strong L h R r s H b D (O l) k π Y W).card:ℝ) < M

lemma scarce (hr : 5*r+3*R ≤ 2*A) (hs : s ≤ R)
    (hx : ∀ i ∈ I, ∃ l, Fits L h R r s H (O l) k π Y i)
    (hf : Few L h R r s H b D M O k π Y W) :
    let V := retain L R O (stop π Y k) I (hot L A D O (stop π Y k) W)
    ((hits π k V W).card:ℝ) ≤ m*M + (erased L b (start Y) I W).card +
      (erased L b (stop π Y k) I W).card := by
  intro V
  let f := fun l => strong L h R r s H b D (O l) k π Y W
  let E := erased L b (start Y) I W
  let E' := erased L b (stop π Y k) I W
  have h₁ : hits π k V W ⊆ (univ.biUnion f ∪ E) ∪ E' := by
    intro i hi
    obtain ⟨hv,hi⟩ := mem_inter.mp hi
    have hu : i ∈ I := (mem_sdiff.mp hv).1
    obtain ⟨l,hl⟩ := hx i hu
    have ht : starts π k W ⊆ W := filter_subset ..
    by_cases he : i ∈ E
    · exact mem_union_left _ (mem_union_right _ he)
    by_cases he' : i ∈ E'
    · exact mem_union_right _ he'
    refine mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨l,mem_univ _,?_⟩))
    exact mem_filter.mpr ⟨mem_univ _,hl,hi,isolate hu (ht hi) he ht,isolate hu (ht hi) he' ht,
      degree hr ⟨l,Gate.near hl hs⟩ hv ht⟩
  have h₂ : ((univ.biUnion f).card:ℝ) ≤ ∑ l, ((f l).card:ℝ) := by exact_mod_cast card_biUnion_le
  have h₃ := h₂.trans (sum_le_sum fun l _ => (hf l).le)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₃
  refine le_trans ?_ (add_le_add (add_le_add h₃ le_rfl) le_rfl)
  exact_mod_cast (card_le_card h₁).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

end Bulk.Road
