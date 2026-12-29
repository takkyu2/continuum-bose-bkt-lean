module

public import Bulk.PruneLaw
public import Bulk.RouteEstimate

/-! # Fixed offers from a table of one-row activities with mutual exclusions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Table

open MeasureTheory Set Classical Block Wire Bulk.Prune
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Gas (D : Table ι) where
  lawAt : Perm ι → Model ι
  S : ι → Set Space
  sets : ∀ i, MeasurableSet (S i)
  row : ∀ π τ i, π i = τ i → (lawAt π).μ i = (lawAt τ).μ i
  common : ∀ π τ, (lawAt π).safe = (lawAt τ).safe
  single : ∀ π i, (lawAt π).μ i (S i) = D.val i (π i)

def allot (D : Table ι) (r : ℝ) (π : Perm ι) (i : ι) (d : Way) :=
  if D.Eligible i (π i) d then r else 0

def proposal (D : Table ι) (r : ℝ) (π : Perm ι) (i : ι) : Paint → ℝ
  | none => 1 - ∑ d, D.allot r π i d
  | some d => D.allot r π i d

variable {D : Table ι} {g : D.Gas} {r : ℝ} {π : Perm ι}

structure Small (g : D.Gas) (r : ℝ) : Prop where
  mat : D.Bounded (8*r)
  costs : ∀ π, D.back π ≠ 0 → ∃ δ : ι → ι → ℝ,
    (∀ i j, 0 ≤ δ i j) ∧ (∀ i j, δ i j = δ j i) ∧ (∀ i, ∑ j, δ i j ≤ 2*r) ∧
    (∀ i, ∀ x ∈ g.S i, ∀ j,
      ((g.lawAt π).μ j).real (g.S j \ (g.lawAt π).safe i x j) ≤ δ i j)

lemma Small.pos (h : Small g r) : 0 < r := by linarith [h.mat.pos]

lemma Small.total (h : Small g r) (π : Perm ι) (i : ι) :
    0 ≤ ∑ d, D.allot r π i d ∧ ∑ d, D.allot r π i d ≤ 4*r := by
  constructor
  · refine Finset.sum_nonneg fun d _ => ?_
    unfold allot;split;exact h.pos.le;exact le_rfl
  · have he (d) : D.allot r π i d ≤ r := by
      unfold allot;split;exact le_rfl;exact h.pos.le
    refine (Finset.sum_le_sum fun d _ => he d).trans ?_
    rw [Finset.sum_const,Finset.card_univ,ways,nsmul_eq_mul]
    norm_num

lemma Small.unit (h : Small g r) (π : Perm ι) (i : ι) : UnitLaw (D.proposal r π i) := by
  constructor
  · rintro (_ | d)
    · rw [proposal];linarith [(h.total π i).2,h.mat.le]
    · rw [proposal,allot];split;exact h.pos.le;exact le_rfl
  · rw [Fintype.sum_option]
    simp [proposal]

lemma Small.valid (h : Small g r) (hb : D.back π ≠ 0) :
    ∃ δ, Valid (g.lawAt π) (4*r) δ (omitCost (D.proposal r π)) g.S .univ := by
  obtain ⟨δ,h0,h1,h2,h3⟩ := h.costs π hb
  refine ⟨δ,by linarith [h.pos],h0,(fun i _ => by linarith [h2 i]),?_,?_,
    g.sets,fun i _ x hx j _ => h3 i x hx j,?_⟩
  · intro i;simpa [omitCost,proposal] using (h.total π i).1
  · intro i;simpa [omitCost,proposal] using (h.total π i).2
  intro i _ hi
  have ha : ∃ d, D.Eligible i (π i) d := by
    by_contra! hn
    exact hi (by simp [omitCost,proposal,allot,hn])
  obtain ⟨d,hd⟩ := ha
  have hh : ∑ j, δ j i = ∑ j, δ i j := Finset.sum_congr rfl fun j _ => h1 j i
  rw [measureReal_def, g.single,hh]
  linarith [h.mat.lower_real hd,h2 i,h.pos]

def Gas.total (g : D.Gas) (π : Perm ι) :=
  D.back π * ENNReal.ofReal ((g.lawAt π).Z g.S .univ)

def Gas.weight (g : D.Gas) (r : ℝ) (t : State ι) :=
  D.back t.1 * ENNReal.ofReal (marks ((g.lawAt t.1).Z g.S) (D.proposal r t.1) .univ t.2)

lemma Small.joint (h : Small g r) (π : Perm ι) :
    ∃ a, RebateLaw (D.proposal r π) a ∧
      ∀ u, g.total π * ENNReal.ofReal (a u) = g.weight r (π,u) := by
  by_cases hb : D.back π = 0
  · exact ⟨_,independent (h.unit π), fun _ => by simp [Gas.total, Gas.weight,hb]⟩
  obtain ⟨_,hv⟩ := h.valid hb
  obtain ⟨a,ha,he⟩ := hv.rebateLaw (h.unit π)
  refine ⟨a,ha,fun u => ?_⟩
  rw [Gas.total,mul_assoc,← ENNReal.ofReal_mul ((g.lawAt π).nn _ _),he]
  rfl

end Bulk.Route.Table
