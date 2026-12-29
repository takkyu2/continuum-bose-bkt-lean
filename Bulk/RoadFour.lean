module

public import Bulk.RoadScarce

/-! # Four alternatives for simultaneous shortages -/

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


lemma failures (ho : Cane.Separated L A O) (ha : 0 < A) (hD : 0 < D)
    (hb : 0 < b) (hr : b ≤ R) (hl : b ≤ L) (hi : 2*N ≤ I.card)
    (hc : C * packing R b ≤ D*N)
    (hR : 5*r+3*R ≤ 2*A) (hs : s ≤ R)
    (hx : ∀ i ∈ I, ∃ l, Fits L h R r s H (O l) k π Y i)
    (hz : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → Spaced L b π Y k i l)
    (hm : m*M ≤ B)
    (hf : Few L h R r s H b D M O k π Y W) :
    C ≤ ((pool L A O (stop π Y k) ∩ W).card:ℝ) ∨
      2*B ≤ ((erased L b (start Y) I W).card:ℝ) ∨
      2*B ≤ ((erased L b (stop π Y k) I W).card:ℝ) ∨
      thin L R N (5*B) O (stop π Y k) π k I W := by
  by_cases hw : C ≤ ((pool L A O (stop π Y k) ∩ W).card:ℝ)
  · exact Or.inl hw
  have he := clean ho ha hD (fun i hi l hl h => (hz l hl i hi h.symm).2)
    hb hr hl hi hc (lt_of_not_ge hw)
  right
  by_cases h₁ : 2*B ≤ ((erased L b (start Y) I W).card:ℝ)
  · exact Or.inl h₁
  right
  by_cases h₂ : 2*B ≤ ((erased L b (stop π Y k) I W).card:ℝ)
  · exact Or.inl h₂
  exact Or.inr ⟨_,he,(scarce hR hs hx hf).trans_lt (by linarith)⟩

lemma four {p p₁ p₂ p₃ p₄ : Finset (Fin n) → Prop}
    (hw : UnitLaw (markWeight α (ι:=Fin n)))
    (h : ∀ W, p W → p₁ W ∨ p₂ W ∨ p₃ W ∨ p₄ W) :
    chance (markWeight α) p ≤ chance (markWeight α) p₁ +
      (chance (markWeight α) p₂ + (chance (markWeight α) p₃ + chance (markWeight α) p₄)) := by
  refine (hw.either h).trans (add_le_add le_rfl ?_)
  exact (hw.either (q:=p₂) (r:=fun W => p₃ W ∨ p₄ W) (fun _ h => h)).trans
    (add_le_add le_rfl (hw.either (fun _ h => h)))

end Bulk.Road
