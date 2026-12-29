module

public import Bulk.RouteSupply

/-! # Allocating a fixed positive part of each eligible matrix entry -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type}


open scoped ENNReal

/-- A weight with interchangeable endpoints. The two tests for using a virtual
destination are separate conditions on the start and end. -/
structure Table (ι : Type) where
  cell : ι → Point
  startOK : ι → Prop
  endOK : Point → ι → Prop
  val : ι → ι → ℝ≥0∞
  back : Perm ι → ℝ≥0∞
  invariant : ∀ π τ, (∀ i, ¬ startOK i → π i = τ i) → back π = back τ

namespace Table

def Eligible (D : Table ι) (i k : ι) (d : Way) :=
  D.startOK i ∧ D.endOK (target (D.cell i) d) k

structure Bounded (D : Table ι) (r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ 1
  upper : ∀ i k, D.val i k ≤ 1
  lower : ∀ i k d, D.Eligible i k d → ENNReal.ofReal (4*r) ≤ D.val i k

def offer (D : Table ι) (r : ℝ) (i k : ι) (d : Way) :=
  if D.Eligible i k d then r / (D.val i k).toReal else 0

def odds (D : Table ι) (r : ℝ) (i k : ι) : Paint → ℝ
  | some d => D.offer r i k d
  | none => 1 - ∑ d, D.offer r i k d

variable {D : Table ι} {r : ℝ} {i k : ι} {d : Way}

lemma Bounded.lower_real (h : D.Bounded r) (he : D.Eligible i k d) :
    4*r ≤ (D.val i k).toReal := by
  have h1 := h.pos
  have h2 := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (h.upper i k))
    (h.lower _ _ _ he)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h2

lemma Bounded.offered (h : D.Bounded r) (he : D.Eligible i k d) :
    r ≤ D.odds r i k (some d) := by
  have h1 := h.lower_real he
  have hp := h.pos
  have h2 := ENNReal.toReal_mono ENNReal.one_ne_top (h.upper i k)
  rw [ENNReal.toReal_one] at h2
  rw [odds,offer,ite_eq_left he,le_div_iff₀ (by linarith)]
  nlinarith

lemma Bounded.quarter (h : D.Bounded r) (i k : ι) (d : Way) : D.offer r i k d ≤ 1/4 := by
  unfold offer
  split
  · rename_i he
    have h1 := h.lower_real he
    have hp := h.pos
    rw [div_le_iff₀ (by linarith)]
    linarith
  · norm_num

lemma Bounded.unit (h : D.Bounded r) (i k : ι) : UnitLaw (D.odds r i k) := by
  constructor
  · rintro (_|d)
    · rw [odds,sub_nonneg]
      refine (Finset.sum_le_sum fun d _ => h.quarter i k d).trans ?_
      rw [Finset.sum_const,Finset.card_univ,ways];norm_num
    · have hr := h.pos
      rw [odds,offer]
      split
      · exact div_nonneg hr.le ENNReal.toReal_nonneg
      · exact le_rfl
  · rw [Fintype.sum_option]
    simp only [odds,sub_add_cancel]

lemma Bounded.equal_mass (h : D.Bounded r) (he : D.Eligible i k d) :
    D.val i k * ENNReal.ofReal (D.odds r i k (some d)) = ENNReal.ofReal r := by
  have hr := h.pos
  have hm := h.lower_real he
  have h1 := ne_top_of_le_ne_top ENNReal.one_ne_top (h.upper i k)
  rw [odds,offer,ite_eq_left he,← ENNReal.ofReal_toReal h1,ENNReal.toReal_ofReal
    ENNReal.toReal_nonneg,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    mul_div_cancel₀ _ (by linarith : (D.val i k).toReal ≠ 0)]

end Table

end Bulk.Route
