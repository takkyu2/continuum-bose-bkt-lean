module

public import Bulk.ForgeShare

/-! # Summation over synchronized legs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Forge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Bay Haven
variable {μ ν : Measure (Paths n j)} {x' y' : Space} {P Q : Paths n j}
open Inward
variable {S : Finset ι} {X Y : ι → Space} {M z₀ : ℝ}
variable {U₁ U₂ : Finset Space} {π : Perm (Fin n)}


def price (β b M D : ℝ) := D*(12*Packing.K/β)+scale b M D

lemma price_nn (hb : 0 < β) (hd : 0 ≤ D) (hs : 0 < b)
    (hm : 0 < M) : 0 ≤ price β b M D := by
  have := Packing.K_pos
  exact add_nonneg (by positivity) (scale_nn hs hm hd)

lemma bill_sum (hb : 0 < β) (hu : 0 ≤ u) (hu' : u ≤ β) (n : ℕ) (b M : ℝ) (hd : 0 ≤ D) :
    (∑ i : Fin n, ∑ w, bill β u b M D i w) ≤
      price β b M D * ∑ i : Fin n, root (age β u i) := by
  have he := sum_le_sum (s:=univ) (fun i _ => share_sum (n:=n) hb hu hu' i)
  rw [← Finset.mul_sum] at he
  simp only [bill,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← Finset.mul_sum]
  rw [sum_comm (f:=fun i w : Fin n => share β u w i)]
  have he' := mul_le_mul_of_nonneg_left he hd
  unfold price
  simp only [div_eq_mul_inv] at *
  linarith

end Bulk.Forge
