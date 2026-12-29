module

public import Bulk.WalkLinear

/-! # Expanding joint failures into unmarked events -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Walk
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}


def miss (F : Point → Prop) (I : Finset Point) : ℝ≥0∞ := if ∀ z ∈ I, F z then 1 else 0

lemma multiply (F : Point → Prop) (I : Finset Point) :
    (∏ z ∈ I, if F z then (1:ℝ≥0∞) else 0) = miss F I := by
  unfold miss
  by_cases he : ∀ z ∈ I, F z
  · rw [ite_eq_left he]
    exact prod_eq_one fun i hi => ite_eq_left (he i hi)
  rw [ite_eq_right he]
  push Not at he
  obtain ⟨i,hi,hi'⟩ := he
  exact prod_eq_zero hi (ite_eq_right hi')

lemma spread (F : Point → Prop) (I : Finset Point) (K : ℝ≥0∞) :
    due K F I ≤ ∑ S ∈ I.powerset, K^(I \ S).card * miss F S := by
  refine le_trans (b:=∏ z ∈ I, ((if F z then (1:ℝ≥0∞) else 0) + K)) ?_ ?_
  · refine Finset.prod_le_prod fun z _ => ?_
    by_cases he : F z
    · rw [ite_eq_left he,ite_eq_left he]
      exact le_add_right le_rfl
    simp [he]
  rw [prod_add]
  exact sum_le_sum fun S _ => le_of_eq (by rw [prod_const,multiply,mul_comm])

lemma powers (I : Finset Point) (K V : ℝ≥0∞) :
    ∑ S ∈ I.powerset, K^(I \ S).card * V^S.card = (V+K)^I.card := by
  rw [← prod_const,prod_add]
  exact sum_congr rfl fun S _ => by rw [prod_const,prod_const,mul_comm]

end Bulk.Walk
