module

public import Bulk.RibbonPad
public import Bulk.RibbonLocal

/-! # A fractional exchange score is controlled by one disjoint collection -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Ribbon
open Half

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V]

theorem matching (A : Finset ι) (v : ι → V) (F : ι × ι → ℝ) (hF : ∀ i, F (i,i) = 0) :
    ∃ M : List (ι × ι), M.Pairwise separate ∧ (∀ a ∈ M, v a.1 = v a.2) ∧ used M = A ∧
      (∑ i ∈ A, ∑ j ∈ A, pick (colour A v) i j * F (i,j)) ≤ 4 * (M.map F).sum := by
  let s := (A ×ˢ A).filter fun a => v a.1 = v a.2
  let p := fun a : ι × ι => pick (colour A v) a.1 a.2
  obtain ⟨N,hn,hs,hv⟩ := greedy p F (fun _ => pick_nn _ _ _)
    (fun i => (pick_sum _ i).le) (fun j => (pick_col _ j).le) s
  have ha : used N ⊆ A := by
    intro i hi
    obtain ⟨a,ha,hi⟩ := used_mem.mp hi
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp (hs _ ha)).1
    simp [ends] at hi
    rcases hi with rfl|rfl <;> assumption
  obtain ⟨M,hm,hc,hu,he⟩ := pad (G:=fun a => v a.1 = v a.2) F hF (fun _ _ => rfl)
    hn (fun a ha => (mem_filter.mp (hs _ ha)).2) ha
  refine ⟨M,hm,hc,hu,?_⟩
  have ht : ∑ a ∈ s, p a * F a = ∑ a ∈ A ×ˢ A, p a * F a := by
    apply sum_subset (filter_subset _ _)
    intro a h hh
    have hi := (mem_product.mp h).1
    have hn : colour A v a.1 ≠ colour A v a.2 :=
      fun e => hh (mem_filter.mpr ⟨h,(separates A v hi e).2⟩)
    simp [p,pick,hn]
  rw [ht,sum_product] at hv
  rw [he]
  exact hv

end Bulk.Ribbon
