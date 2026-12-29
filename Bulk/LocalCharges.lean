module

public import Bulk.LocalSelected
public import Bulk.TrialBasic
public import Bulk.TrialBasicTrace

/-! # A single field for the count of occupied boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

variable {w : Space → ℝ≥0∞} {r ρ L A : ℝ} {n m : ℕ}
open Removal

variable {k : ℕ} [NeZero k] {M b : ℝ}

def test (L M : ℝ) {k : ℕ} (a : Fin 3 → ZMod k) (X : Fin n → Space) : ℝ :=
  if M ≤ (boxCount L k {a} X : ℝ) then 1 else 0

def count (L M : ℝ) (k : ℕ) [NeZero k] (X : Fin n → Space) : ℝ :=
  ∑ a : Fin 3 → ZMod k, test L M a X

lemma count_card (L M : ℝ) (k : ℕ) [NeZero k] (X : Fin n → Space) :
    count L M k X = (busy L M k X).card := by
  rw [busy_size]
  simp [count,test]

omit [NeZero k] in
lemma test_pot (hL : 0 < L) (M : ℝ) (a : Fin 3 → ZMod k) :
    IsPotential L (test (n:=n) L M a) :=
  isPotential_comp_boxCount hL k {a} n fun j => if M ≤ (j:ℝ) then 1 else 0

lemma count_pot (hL : 0 < L) (M : ℝ) (k : ℕ) [NeZero k] :
    IsPotential L (count (n:=n) L M k) := by
  unfold count
  simpa only [one_mul] using TrialBasic.isPotential_convex
    (fun a : Fin 3 → ZMod k => test_pot (n:=n) hL M a) (fun _ => 1)

def charge (L M b : ℝ) (k : ℕ) [NeZero k] (X : Fin n → Space) : ℝ :=
  n - (k:ℝ)^3 * M - b * count L M k X

lemma charge_pot (hL : 0 < L) (M b : ℝ) (k : ℕ) [NeZero k] :
    IsPotential L (charge (n:=n) L M b k) := by
  exact isPotential_sub (isPotential_const L n _) (isPotential_const_mul (count_pot hL M k) _)

lemma charge_limit (L : ℝ) {M : ℝ} (hM : 0 ≤ M) (b : ℝ) (k : ℕ) [NeZero k]
    (X : Fin n → Space) :
    charge L M b k X ≤
      boxCount L k (busy L M k X) X - (busy L M k X).card * b := by
  rw [charge,count_card,mul_comm b]
  exact sub_le_sub (busy_count L hM k X) le_rfl

end Bulk.Local
