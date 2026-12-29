module

public import Bulk.BatchBlock
public import Bulk.BatchJoint
public import Bulk.BatchGlue

/-! # The density splits with only a relabelling-invariant exclusion between the groups -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open PieceBounds
variable {m n k : ℕ} {L r : ℝ}

def partA (e : Fin m ⊕ Fin n ≃ Fin k) (i : Fin m) := e (.inl i)
def partB (e : Fin m ⊕ Fin n ≃ Fin k) (j : Fin n) := e (.inr j)

def clean (L r : ℝ) (x : Sites k) : Prop :=
  ∀ i j, i ≠ j → r < torusNorm L (x i - x j)

lemma clean_glue (e : Fin m ⊕ Fin n ≃ Fin k) (L r : ℝ) (x : Sites m) (y : Sites n) :
    clean L r (glue e x y) ↔ clean L r x ∧ clean L r y ∧
      ∀ i j, r < torusNorm L (x i-y j) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_,fun i j hij => ?_,fun i j => ?_⟩
    · simpa using h (e (.inl i)) (e (.inl j)) (by simpa)
    · simpa using h (e (.inr i)) (e (.inr j)) (by simpa)
    · simpa using h (e (.inl i)) (e (.inr j)) (by simp)
  · rintro ⟨hx,hy,ha⟩ i j hij
    obtain ⟨i | i,rfl⟩ := e.surjective i <;> obtain ⟨j | j,rfl⟩ := e.surjective j
    · simpa using hx i j (by rintro rfl;contradiction)
    · simpa using ha i j
    · rw [Choice.torusNorm_sub_comm];simpa using ha j i
    · simpa using hy i j (by rintro rfl;contradiction)

lemma base_clean (h : Rows k) (L r : ℝ) (x : Sites k) :
    base L r h x = if clean L r x then (∏ i, h i (x i)).toReal else 0 := by
  by_cases he : clean L r x
  · rw [ite_eq_left he]
    unfold clean at he
    unfold base plain exclusionDensity;rw [ite_eq_left he]
  · rw [ite_eq_right he]
    unfold clean at he
    unfold base plain exclusionDensity;rw [ite_eq_right he];rfl

lemma base_join (e : Fin m ⊕ Fin n ≃ Fin k) (h : Rows k) (L r : ℝ) (u : Sites m × Sites n) :
    base L r h (joins e u) =
      joint (base L r (h ∘ partA e)) (base L r (h ∘ partB e)) (apart L r) u := by
  obtain ⟨x,y⟩ := u
  change base L r h (glue e x y) =
    base L r (h ∘ partA e) x * (base L r (h ∘ partB e) y * apart L r x y)
  have he : (∏ i, h i (glue e x y i)) =
      (∏ i, (h ∘ partA e) i (x i)) * (∏ i, (h ∘ partB e) i (y i)) := by
    rw [← Equiv.prod_comp e,Fintype.prod_sum_type]
    simp only [glue_inl,glue_inr,partA,partB,Function.comp_apply]
  simp only [base_clean,he,clean_glue,ENNReal.toReal_mul,apart]
  split_ifs <;> simp_all

end Bulk.Batch
