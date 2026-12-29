module

public import Bulk.LaneSingle

/-! # Recombination after summing the exceptional set -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lane
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
variable {Z : Finset Point} {O : Point → Space} {X Y : Fin n → Space} {S : Finset G}


def loaded (U₀ : Finset (Fin n)) (g p f : ℕ) (ε : ℝ) (π : Perm (Fin n)) (K : ℝ≥0∞) (F : Point → Prop) :=
  ENNReal.ofReal (Tally.score U₀ π) +
    ∑ W ∈ (region g f).powerset, toll g p f ε W * due K F W

lemma reassemble (U₀ : Finset (Fin n)) (g p f : ℕ) (ε : ℝ) (u : Perm (Fin n) → ℝ≥0∞)
    (K : ℝ≥0∞) (F : Perm (Fin n) → Point → Prop) :
    (∑ π, loaded U₀ g p f ε π K (F π) * u π) =
      (∑ π, u π * ENNReal.ofReal (Tally.score U₀ π)) +
      ∑ W ∈ (region g f).powerset, toll g p f ε W *
        ∑ π, due K (F π) W * u π := by
  simp only [loaded,add_mul,sum_add_distrib,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (s := (region g f).powerset)]
  exact congrArg (· + _) (sum_congr rfl fun _ _ => mul_comm ..)

lemma collect [Fintype ι] (U₀ : Finset (Fin n)) (w : ι → Perm (Fin n) → ℝ≥0∞)
    (u : Perm (Fin n) → ℝ≥0∞)
    (h : ∀ π, ∑ S, w S π = u π)
    (F : ι → Perm (Fin n) → Point → Prop)
    (H : Perm (Fin n) → Point → Prop)
    (hb : ∀ π, ∀ W ∈ (region g f).powerset,
      (∑ S, if ∀ z ∈ W, F S π z then w S π else 0) ≤ due K (H π) W * u π)
    (hs : ∀ S, (∑ π, w S π) * wanted g p f ≤ (∑ π, w S π * ENNReal.ofReal (Tally.score U₀ π)) +
      ∑ W ∈ (region g f).powerset, toll g p f ε W *
        ∑ π, if ∀ z ∈ W, F S π z then w S π else 0) :
    (∑ π, u π) * wanted g p f ≤ ∑ π, loaded U₀ g p f ε π K (H π) * u π := by
  have h₁ := sum_le_sum (s:=univ) fun S _ => hs S
  rw [← sum_mul,sum_comm,sum_add_distrib,sum_comm (s:=univ) (t:=univ) (f:=fun S π =>
    w S π * ENNReal.ofReal (Tally.score U₀ π)),sum_comm (s:=univ) (t:=(region g f).powerset)] at h₁
  simp only [← sum_mul,← mul_sum,h] at h₁
  rw [reassemble]
  refine h₁.trans (add_le_add le_rfl (sum_le_sum fun W hw => ?_))
  rw [sum_comm]
  exact mul_le_mul_right (sum_le_sum fun π _ => hb π W hw) _

end Bulk.Lane
