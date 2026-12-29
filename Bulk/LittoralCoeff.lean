module

public import Bulk.EstuarySector
public import Bulk.CutJensen

/-! # Marking a finite family of disjoint cycles -/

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

section
variable {α β : Type}

def coeff (A : Finset α) (f : α → ℝ≥0∞) (r : ℕ) :=
  ∑ B ∈ A.powersetCard r, ∏ i ∈ B, f i

@[simp] lemma coeff_zero (A : Finset α) (f : α → ℝ≥0∞) : coeff A f 0 = 1 := by
  simp [coeff]

lemma coeff_map (e : α ↪ β) (F : β → ℝ≥0∞) (A : Finset α) (r : ℕ) :
    coeff (A.map e) F r = coeff A (fun i => F (e i)) r := by
  rw [coeff,powersetCard_map,sum_map]
  exact sum_congr rfl fun T _ => prod_map T e F

lemma coeff_sum (A : Finset α) (f : α → ℝ≥0∞) (h : A.card ≤ N) :
    ∑ r ∈ range (N+1), coeff A f r = ∏ i ∈ A, (1 + f i) := by
  classical
  rw [prod_one_add]
  have he : A.powerset = (range (N+1)).biUnion fun r => A.powersetCard r := by
    ext B
    rw [mem_biUnion,mem_powerset]
    refine ⟨fun hB => ⟨B.card,mem_range.mpr (by have := card_le_card hB;omega),
      mem_powersetCard.mpr ⟨hB,rfl⟩⟩,?_⟩
    rintro ⟨r,_,hr⟩
    exact (mem_powersetCard.mp hr).1
  rw [he,sum_biUnion]
  · rfl
  intro r _ s _ hrs
  exact disjoint_left.mpr fun B hr hs =>
    hrs ((mem_powersetCard.mp hr).2.symm.trans (mem_powersetCard.mp hs).2)

variable [DecidableEq α]

lemma coeff_step (A : Finset α) (f : α → ℝ≥0∞) (r : ℕ) :
    ((r+1:ℕ):ℝ≥0∞) * coeff A f (r+1) = ∑ i ∈ A, f i * coeff (A.erase i) f r := by
  have eq (B : Finset α) (hB : B ∈ A.powersetCard (r+1)) :
      ((r+1:ℕ):ℝ≥0∞) * (∏ j ∈ B, f j) =
        ∑ i ∈ A, if i ∈ B then (∏ j ∈ B, f j) else 0 := by
    obtain ⟨hb,hc⟩ := mem_powersetCard.mp hB
    have ht : A.filter (· ∈ B) = B := by ext i;simp [and_iff_right_of_imp (@hb i)]
    rw [← sum_filter,ht,sum_const,hc,nsmul_eq_mul]
  rw [coeff,mul_sum,sum_congr rfl eq,sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter,coeff,mul_sum]
  symm
  refine sum_bij' (fun B _ => insert i B) (fun B _ => B.erase i) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hb,hc⟩ := mem_powersetCard.mp hB
    have hn : i ∉ B := fun h => notMem_erase _ _ (hb h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (hb.trans (erase_subset ..)),
      by rw [card_insert_of_notMem hn,hc]⟩,mem_insert_self ..⟩
  · intro B hB
    obtain ⟨ht,h⟩ := mem_filter.mp hB
    obtain ⟨hb,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨erase_subset_erase i hb,by rw [card_erase_of_mem h,hc];omega⟩
  · intro B hB
    exact erase_insert (fun h => notMem_erase _ _ ((mem_powersetCard.mp hB).1 h))
  · intro B hB
    exact insert_erase (mem_filter.mp hB).2
  · intro B hB
    exact (prod_insert (fun h => notMem_erase _ _ ((mem_powersetCard.mp hB).1 h))).symm

end

end Bulk.Littoral
