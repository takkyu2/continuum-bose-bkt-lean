module

public import Bulk.LittoralCoeff

/-! # One factor per cycle, including the trivial cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Littoral
open MeasureTheory Finset
open scoped ENNReal Nat
open BoseGas2D.Gas (orbit links pairSum)
open Shore (dens dens_meas)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {q k n m i j r l N : ℕ} {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {g : S → ℝ} {a b x y C : ℝ}
    {π : Perm ι} {σ : Perm κ} {X : ι → S} {Y : κ → S}

open BoseGas2D.Gas.Tag (mapped block relabel size)

def cycles (π : Perm ι) := univ.image (orbit π)

lemma cycles_card (π : Perm ι) : (cycles π).card ≤ Fintype.card ι :=
  card_image_le.trans (card_univ.le)

lemma cycles_map (π : Perm ι) (e : ι ≃ κ) :
    cycles (e.permCongr π) = (cycles π).map (mapEmbedding e.toEmbedding).toEmbedding := by
  ext C
  simp only [cycles,mem_image,mem_univ,true_and,mem_map]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    exact ⟨orbit π y,⟨y,rfl⟩,(relabel _ _ _).symm⟩
  rintro ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨e i,relabel _ _ _⟩

lemma cycles_strip [NeZero k] (π : Perm ι) (a : Fin k) :
    let σ := sumCongr (finRotate k) π
    (cycles σ).erase (orbit σ (Sum.inl a)) =
      (cycles π).map (mapEmbedding (Function.Embedding.inr : ι ↪ Fin k ⊕ ι)).toEmbedding := by
  intro σ
  have hr (i : ι) : orbit σ (Sum.inr i) = (orbit π i).map Function.Embedding.inr :=
    mapped (π:=π) (σ:=σ) Function.Embedding.inr (fun _ => rfl) i
  ext C
  simp only [cycles,mem_erase,mem_image,mem_univ,true_and,mem_map]
  constructor
  · rintro ⟨h,⟨x,rfl⟩⟩
    cases x with
    | inl b => exact (h (by unfold σ;rw [block,block])).elim
    | inr i => exact ⟨orbit π i,⟨i,rfl⟩,(hr i).symm⟩
  rintro ⟨_,⟨i,rfl⟩,rfl⟩
  refine ⟨?_,⟨Sum.inr i,hr i⟩⟩
  change (orbit π i).map Function.Embedding.inr ≠ orbit σ (Sum.inl a)
  rw [show orbit σ (Sum.inl a) = _ from block π a]
  intro h
  have hm : Sum.inl a ∈ (orbit π i).map (Function.Embedding.inr : ι ↪ Fin k ⊕ ι) :=
    h.symm ▸ mem_map_of_mem _ (mem_univ a)
  simp at hm

lemma cycles_group {R : Type} [AddCommMonoid R] (π : Perm ι) (f : Finset ι → ι → R) :
    ∑ i, f (orbit π i) i = ∑ C ∈ cycles π, ∑ i ∈ C, f C i := by
  have h : ∀ i, orbit π i ∈ cycles π := fun i => mem_image_of_mem _ (mem_univ i)
  calc
    _ = ∑ i, ∑ C ∈ cycles π, if orbit π i = C then f C i else 0 := by
      simp [h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun C hC => ?_
      obtain ⟨i,_,hi⟩ := mem_image.mp hC
      rw [← sum_filter,Half.orbit_fiber π C i hi]

lemma cycles_sum (π : Perm ι) (f : Finset ι → ℝ≥0∞) :
    ∑ C ∈ cycles π, f C =
      ∑ i, ((orbit π i).card:ℝ≥0∞)⁻¹ * f (orbit π i) := by
  rw [cycles_group π (fun C _ => (C.card:ℝ≥0∞)⁻¹ * f C)]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp hC
  have hp : ((orbit π i).card:ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (size π i).1
  rw [sum_const,nsmul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel hp (ENNReal.natCast_ne_top _),one_mul]

end Bulk.Littoral
