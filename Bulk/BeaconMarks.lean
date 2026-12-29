module

public import Bulk.Marks
public import Bulk.BraidPayment

/-! # First and second moments of independent sampling without introducing a second ensemble -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route
open scoped ENNReal

variable {n j J b m k N : ℕ} {p q ε η D H r : ℝ}


open Wire

def chosen (i : Fin n) (σ : Finset (Fin n)) : ℝ := if i ∈ σ then 1 else 0

lemma chosen_nn (i : Fin n) (σ : Finset (Fin n)) : 0 ≤ chosen i σ := by
  unfold chosen; split <;> norm_num

lemma marks_unit {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) :
    UnitLaw (markWeight α (ι := Fin n)) := by
  refine ⟨Marks.markWeight_nonneg ha ha',?_⟩
  simpa using Marks.sum_markWeight_mul_prod α (fun _ : Fin n => (1:ℝ))

def avoid (i t : Fin n) : ℝ := if t = i then 0 else 1

lemma avoid_sum (σ : Finset (Fin n)) (i : Fin n) :
    (∏ t ∈ σ, avoid i t) = 1 - chosen i σ := by
  by_cases h : i ∈ σ <;> simp [avoid,chosen,h,Finset.prod_ite_eq']

variable {α : ℝ} {i t : Fin n}

lemma first (h : UnitLaw (markWeight α (ι := Fin n))) (i : Fin n) :
    avg (markWeight α) (chosen i) = α := by
  have he (t) : α * avoid i t + (1-α) = if t = i then 1-α else 1 := by
    unfold avoid; split <;> ring
  have hh : avg (markWeight α) (fun σ => 1 - chosen i σ) = 1 - α := by
    simp only [avg,← avoid_sum,Marks.sum_markWeight_mul_prod,he,Finset.prod_ite_eq',
      Finset.mem_univ,ite_true]
  rw [avg_sub,h.const] at hh
  linarith

lemma two (h : UnitLaw (markWeight α (ι := Fin n))) (hne : i ≠ t) :
    avg (markWeight α) (fun σ => chosen i σ * chosen t σ) = α^2 := by
  have he (k) : α * (avoid i k * avoid t k) + (1-α) =
      (if k = i then 1-α else 1) * (if k = t then 1-α else 1) := by
    unfold avoid
    split_ifs with hi ht
    · exact (hne (hi.symm.trans ht)).elim
    all_goals ring
  have h1 := Marks.sum_markWeight_mul_prod α (fun k => avoid i k * avoid t k)
  simp only [he,Finset.prod_mul_distrib,avoid_sum,Finset.prod_ite_eq',
    Finset.mem_univ,ite_true] at h1
  have h2 (σ : Finset (Fin n)) : (1 - chosen i σ) * (1 - chosen t σ) =
      1 - chosen i σ - chosen t σ + chosen i σ * chosen t σ := by ring
  change avg (markWeight α) (fun σ => (1 - chosen i σ) * (1 - chosen t σ)) = _ at h1
  simp only [h2,avg_add,avg_sub,first h,h.const] at h1
  linarith only [h1]

end Bulk.Turn.Beacon
