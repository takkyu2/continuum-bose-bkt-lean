module

public import Bulk.LanePool

/-! # Charging a missing site to one of a fixed number of distinct rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lane
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}


variable [DecidableEq ι] {P : Point → Finset ι} {W : Finset Point} {I S : Finset ι}

def Drop (c : ℕ) (P : Point → Finset ι) (S : Finset ι) (z : Point) :=
  (P z \ S).card < c

def due (K : ℝ≥0∞) (F : Point → Prop) (W : Finset Point) :=
  ∏ z ∈ W, if F z then 1 else K

def claim (c : ℕ) (P : Point → Finset ι) (w : Finset ι → ℝ≥0∞)
    (W : Finset Point) (I S : Finset ι) :=
  if I ⊆ S ∧ ∀ z ∈ W, Drop c P S z then w S else 0

lemma require_hit (w : Finset ι → ℝ≥0∞) (W : Finset Point) (I S : Finset ι)
    {z : Point} {J : Finset ι} (hj : J ⊆ P z) (hc : J.card = c) :
    claim c P w (insert z W) I S ≤ ∑ i ∈ J, claim c P w W (insert i I) S := by
  unfold claim
  by_cases he : I ⊆ S ∧ ∀ t ∈ insert z W, Drop c P S t
  · have hh := he.2 z (mem_insert_self ..)
    have : ∃ i ∈ J, i ∈ S := by
      by_contra! hn
      have hs : J ⊆ P z \ S := fun i hi => mem_sdiff.mpr ⟨hj hi,hn i hi⟩
      exact (not_le.mpr hh) (hc ▸ card_le_card hs)
    obtain ⟨i,hi,hi'⟩ := this
    refine le_trans ?_ (single_le_sum (f:=fun i =>
      if insert i I ⊆ S ∧ ∀ z ∈ W, Drop c P S z then w S else 0) (fun _ _ => bot_le) hi)
    rw [ite_eq_left he,ite_eq_left (show insert i I ⊆ S ∧ ∀ z ∈ W, Drop c P S z from
      ⟨insert_subset hi' he.1,fun _ ht => he.2 _ (mem_insert_of_mem ht)⟩)]
  rw [ite_eq_right he]
  exact bot_le

end Bulk.Lane
