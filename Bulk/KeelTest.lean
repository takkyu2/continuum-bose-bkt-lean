module

public import Bulk.KeelParts

/-! # Endpoint tests and a finite-volume reduction before spatial integration -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Keel
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] {n m j k r a : ℕ}
    {v : Space → ℝ≥0∞} {L T t s d : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}
    {e : Deck.Map (Fin n) k r} {hn : n = r*(k+1)+m} {P Q : Vec Space n}

open Wire

def holds (F : Space → Space → Prop) (e : Deck.Map (Fin n) k r) (P : Vec Space n) :=
  ∏ i, flag (F (P (first e i)) (P (last e i)))

lemma flags (F : Space → Space → Prop) (e : Deck.Map (Fin n) k r) (P : Vec Space n)
    (ρ : Perm (Fin n)) :
    flag (Valid ρ (fun i j => F (P i) (P j)) e) = holds F e P * flag (Follows e ρ) := by
  by_cases he : ∀ i, F (P (first e i)) (P (last e i))
  · rw [Valid,and_iff_left he]
    simp [holds,flag,he]
  have hn := he
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hz : holds F e P = 0 := prod_eq_zero (mem_univ i) (by simp [flag,hi])
  rw [hz,zero_mul];simp [Valid,flag,hn]

def tail (α : ℝ) (k r : ℕ) (F : Space → Space → Prop) (ρ : Perm (Fin n)) (P : Vec Space n) :=
  ENNReal.ofReal (chance (markWeight α) (fun U =>
    r ≤ (counted ρ k (fun i j => F (P i) (P j)) U).card))

lemma sum_bits {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (k r : ℕ)
    (F : Space → Space → Prop) (P : Vec Space n) (g : Perm (Fin n) → ℝ≥0∞) :
    (r ! : ℝ≥0∞) * ∑ ρ, tail α k r F ρ P * g ρ ≤
      (ENNReal.ofReal α)^r * ∑ e : Deck.Map (Fin n) k r, holds F e P *
        ∑ ρ, flag (Follows e ρ) * g ρ := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc (r ! : ℝ≥0∞)]
  refine le_trans (sum_le_sum (fun ρ _ => mul_le_mul_left
    (Deck.cost ha ha' ρ k r (fun i j => F (P i) (P j))) (g ρ))) ?_
  simp only [flags,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  rw [sum_comm]

lemma pair (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (e : Deck.Map (Fin n) k r) (hn : n = r*(k+1)+m) (P : Vec Space n) (F : Space → Space → Prop) :
    holds F e P * (∑ ρ, flag (Follows e ρ) * (Half.heat hv hL ht n).1 P (P ∘ ρ)) ≤
      (holds F e P * links L t e P) * (symHeat v L t (endVec (source e hn) P) (endVec (source e hn) P)
        + symHeat v L t (endVec (sink e hn) P) (endVec (sink e hn) P)) := by
  rw [mul_assoc]
  refine mul_le_mul_right ((sum_heat hv hL ht e hn P).trans (mul_le_mul_right ?_ _)) _
  simpa using Pond.sym_trade hv hL ht (show (1:ℝ≥0∞)*1=1 by simp)
    (endVec (source e hn) P) (endVec (sink e hn) P)

end Bulk.Keel
