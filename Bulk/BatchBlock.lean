module

public import Bulk.BatchTorus
public import Bulk.ChoiceOverlap

/-! # Removing the obstacles created by a frozen set of labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open PieceBounds
variable {m n k : ℕ} {L r : ℝ}

abbrev Rows (k : ℕ) := Fin k → Space → ℝ≥0∞
abbrev Sites (k : ℕ) := Fin k → Space

def block (L r : ℝ) (h : Rows m) (y : Sites n) : Rows m :=
  fun i x => if ∀ j, r < torusNorm L (x-y j) then h i x else 0

structure Laws (h : Rows k) : Prop where
  meas : ∀ i, Measurable (h i)
  mass : ∀ i, ∫⁻ x, h i x ≤ 1

variable {h : Rows k}

lemma Laws.density (hh : Laws h) (L r : ℝ) : Density (exclusionDensity L r h) :=
  ⟨Choice.measurable_exclusionDensity L r hh.meas,
    ne_top_of_le_ne_top ENNReal.one_ne_top (Choice.lintegral_exclusionDensity_le_one L r hh.meas hh.mass)⟩

lemma Laws.sub (hh : Laws h) (u : Fin m → Fin k) : Laws (h ∘ u) :=
  ⟨fun i => hh.meas (u i),fun i => hh.mass (u i)⟩

lemma Laws.frozen (hh : Laws h) (L r : ℝ) (y : Sites n) : Laws (block L r h y) := by
  constructor
  · intro i
    unfold block
    apply Measurable.ite _ (hh.meas i) measurable_const
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const
      ((Choice.measurable_torusNorm L).comp (by fun_prop))
  · intro i
    exact le_trans (lintegral_mono fun x => show block L r h y i x ≤ h i x by
      unfold block;split <;> simp) (hh.mass i)

def base (L r : ℝ) (h : Rows k) := plain (exclusionDensity L r h)

lemma nonzero {x : Sites k} (hx : base L r h x ≠ 0) (i : Fin k) : h i (x i) ≠ 0 := by
  intro hi
  apply hx
  unfold base plain exclusionDensity
  split
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,ENNReal.toReal_zero]
  · rfl

lemma base_block (h : Rows m) (y : Sites n) (L r : ℝ) :
    base L r (block L r h y) = left (base L r h) (apart L r) y := by
  funext x
  unfold left apart
  split
  · rename_i h1
    rw [mul_one]
    simp [base,plain,exclusionDensity,block,h1]
    split_ifs <;> rfl
  · rename_i h1
    push Not at h1
    obtain ⟨i,j,hj⟩ := h1
    have he : block L r h y i (x i) = 0 := ite_eq_right fun hp => hj.not_gt (hp j)
    rw [mul_zero]
    unfold base plain exclusionDensity
    split
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) he,ENNReal.toReal_zero]
    · rfl

lemma base_block' (h : Rows n) (x : Sites m) (L r : ℝ) :
    base L r (block L r h x) = right (base L r h) (apart L r) x := by
  rw [base_block];funext y
  exact congrArg (base L r h y * ·) (apart_flip L r y x)

end Bulk.Batch
