module

public import Bulk.InwardCount
public import Bulk.InwardHeat

/-! # Summing pairs without charging a full period for every pair of legs -/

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

def share (β u : ℝ) (i v : Fin n) := if v ∈ prior β u i then peak (age β u i) else 0

def ticket (β u b : ℝ) (i v : Fin n) := share β u i v + share β u v i +
  if i = v then 64*Packing.K/b^2 * root (age β u i) else 0

lemma share_nn (hb : 0 < β) (hu : 0 ≤ u) (hu' : u ≤ β) (i v : Fin n) :
    0 ≤ share β u i v := by
  unfold share;split
  · exact (peak_pos (age_nn hb hu hu' _)).le
  exact le_rfl

lemma ticket_nn (hb : 0 < β) (hu : 0 ≤ u) (hu' : u ≤ β) (b : ℝ) (i v : Fin n) :
    0 ≤ ticket β u b i v := by
  refine add_nonneg (add_nonneg (share_nn hb hu hu' _ _) (share_nn hb hu hu' _ _)) ?_
  split
  · exact mul_nonneg (by have := Packing.K_pos;positivity) (root_pos (age_nn hb hu hu' i)).le
  exact le_rfl

lemma share_sum (hb : 0 < β) (hu : 0 ≤ u) (hu' : u ≤ β) (i : Fin n) :
    (∑ v, share β u i v) ≤ (6*Packing.K/β)*root (age β u i) := by
  have ht := age_nn hb hu hu' i
  unfold share
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have hh : ((prior β u i).card:ℝ) ≤ 6*(1+age β u i)/β :=
    (prior_bound hb hu hu' i).trans (by gcongr;linarith)
  refine (mul_le_mul_of_nonneg_right hh (peak_pos ht).le).trans_eq ?_
  rw [show 6*(1+age β u i)/β*peak (age β u i) =
    6/β*((1+age β u i)*peak (age β u i)) by ring,peak_eq ht]
  ring

lemma ticket_sum (hb : 0 < β) (hu : 0 ≤ u) (hu' : u ≤ β) (n : ℕ) (b : ℝ) :
    (∑ i : Fin n, ∑ v, ticket β u b i v) ≤
      (12*Packing.K/β+64*Packing.K/b^2) * ∑ i : Fin n, root (age β u i) := by
  have he := sum_le_sum (s:=univ) (fun i _ => share_sum (n:=n) hb hu hu' i)
  rw [← Finset.mul_sum] at he
  simp only [ticket,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  rw [Finset.sum_comm (f:=fun i v : Fin n => share β u v i),← Finset.mul_sum]
  simp only [div_eq_mul_inv] at *
  linarith

end Bulk.Inward
