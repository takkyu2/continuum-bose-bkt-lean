module

public import Bulk.PruneWindow
public import Bulk.PruneJoint
public import Bulk.PruneSymmetry
public import Bulk.BraidLaw

/-! # A nearly unbiased payment from the mass of a single row -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Table
open Bulk.Wire Bulk.Prune Bulk.Block Classical MeasureTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j M : ℕ}
  {D : Table ι} {g : D.Gas} {π : Perm ι} {r ε p η K B : ℝ} {d : Way} {i k : ι} {S U : Finset ι}


structure Fine (g : D.Gas) (r η : ℝ) : Prop extends Small g r where
  nn : 0 ≤ η
  le : η ≤ 1
  budget : ∀ π, D.back π ≠ 0 → ∀ i, ∃ δ : ι → ℝ, (∀ k, 0 ≤ δ k) ∧
    (∑ k, δ k) ≤ η * (32*r) ∧ ∀ k, ∀ x ∈ g.S k,
      ((g.lawAt π).μ i).real (g.S i \ (g.lawAt π).safe k x i) ≤ δ k

def paid (D : Table ι) (η : ℝ) (i t : ι) := (1-η) * (D.val i t).toReal

def Gas.rateLaw (g : D.Gas) (r : ℝ) (π : Perm ι) :=
  marks ((g.lawAt π).Z g.S) (D.proposal r π) .univ

def Gas.part (g : D.Gas) (π : Perm ι) (U : Finset ι) := (g.lawAt π).Z g.S U

omit [DecidableEq ι] in
lemma Fine.pay (h : Fine g r η) : Braid.Pay (D.paid η) := by
  constructor
  · intro i t
    exact mul_nonneg (sub_nonneg.mpr h.le) ENNReal.toReal_nonneg
  · intro i t
    have he := ENNReal.toReal_mono ENNReal.one_ne_top (h.mat.upper i t)
    rw [ENNReal.toReal_one] at he
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg (sub_le_self _ h.nn)).trans he

lemma Fine.single (h : Fine g r η) (hb : D.back π ≠ 0) (hi : D.Eligible i (π i) d)
    (hU : i ∈ U) :
    D.paid η i (π i) * g.part π (U.erase i) ≤ g.part π U ∧
      g.part π U ≤ (D.val i (π i)).toReal * g.part π (U.erase i) := by
  obtain ⟨δ,h0,h1,h2⟩ := h.budget π hb i
  have hx (y) (hy : y ∈ (g.lawAt π).event (U.erase i) g.S) :
      D.paid η i (π i) ≤ ((g.lawAt π).μ i).real ((g.lawAt π).free g.S (U.erase i) i y) := by
    have ha := Prune.Model.loss_bound (δ:=δ) (fun k _ => h2 k) hy
    rw [measureReal_def,g.single] at ha
    have hd := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (U.erase i))
      (fun k _ _ => h0 k)).trans h1
    have he := mul_le_mul_of_nonneg_left (h.mat.lower_real hi) h.nn
    unfold paid
    linarith only [ha,hd,he]
  have he := Prune.Model.between g.sets (Finset.notMem_erase i U) (h.pay.nn i (π i)) hx
  rwa [Finset.insert_erase hU,measureReal_def,g.single] at he

lemma Fine.law_nn (h : Fine g r η) (hb : D.back π ≠ 0) (c : ι → Paint) :
    0 ≤ g.rateLaw r π c := by
  obtain ⟨_,hv⟩ := h.valid hb
  exact hv.marks_nn (h.unit π) c

lemma Fine.mean (h : Fine g r η) (π : Perm ι) (d : Way) (S : Finset ι) :
    avg (g.rateLaw r π) (fun c => ∏ i ∈ S, Braid.fee (D.paid η) d (π,c) i) =
      g.part π (.univ \ S) * ∏ i ∈ S, D.allot r π i d * D.paid η i (π i) :=
  Prune.joint _ (h.unit π) S d (fun i => D.paid η i (π i))

end Bulk.Route.Table
