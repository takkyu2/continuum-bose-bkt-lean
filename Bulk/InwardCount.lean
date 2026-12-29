module

public import Bulk.InwardAge

/-! # There are few other points of the same phase close to a boundary -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inward
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Space} {g : Ω' → Space}

def prior (β u : ℝ) (i : Fin n) :=
  univ.filter fun v => i ≠ v ∧ age β u v ≤ age β u i

lemma count_indices (hb : 0 < β) (ht : 0 ≤ t) (S : Finset ι)
    (f : ι → ℕ) (hf : Function.Injective f) (he : ∀ i ∈ S, (f i:ℝ)*β ≤ t) :
    (S.card:ℝ) ≤ t/β+1 := by
  have hh : S.image f ⊆ range (⌊t/β⌋₊+1) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor ((le_div_iff₀ hb).mpr (he i hi))))
  have hm := card_le_card hh
  rw [card_range,card_image_of_injective _ hf] at hm
  exact (show (S.card:ℝ) ≤ (⌊t/β⌋₊:ℝ)+1 by exact_mod_cast hm).trans
    (by gcongr;exact Nat.floor_le (by positivity))

lemma prior_bound (hb : 0 < β) (hu : 0 ≤ u) (hu' : u ≤ β) (i : Fin n) :
    ((prior β u i).card:ℝ) ≤ 6*age β u i/β := by
  have ht := age_nn hb hu hu' i
  rcases (prior β u i).eq_empty_or_nonempty with e|⟨v,hv⟩
  · rw [e,card_empty,Nat.cast_zero];positivity
  obtain ⟨hne,hv'⟩ := (mem_filter.mp hv).2
  have hd := distinct hb hu hu' hne
  let U := univ.filter (fun a : Fin n => ago β u a ≤ age β u i)
  let V := univ.filter (fun a : Fin n => left β u a ≤ age β u i)
  have h₁ := count_indices hb ht U Fin.val Fin.val_injective (fun a ha =>
    le_trans (le_add_of_nonneg_right hu) (mem_filter.mp ha).2)
  have h₂ := count_indices hb ht V (fun a => a.rev.val) (by
    intro a z he;exact Fin.rev_injective (Fin.ext he))
    (fun a ha => (left_lower hb hu' a).trans (mem_filter.mp ha).2)
  have hh : prior β u i ⊆ U ∪ V := by
    intro a ha
    rcases min_le_iff.mp (mem_filter.mp ha).2.2 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have he : ((prior β u i).card:ℝ) ≤ U.card + (V.card:ℝ) :=
    by exact_mod_cast (card_le_card hh).trans (card_union_le _ _)
  have hr : 1 ≤ 2*age β u i/β := (one_le_div hb).mpr (by linarith)
  simp only [div_eq_mul_inv] at *
  linarith

end Bulk.Inward
