module

public import Bulk.DeckWitness
public import Bulk.DeckBits

/-! # The bit average for a fixed ordered list of strings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Deck
open Finset Wire Sail Classical
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t j : ℕ}
    {π τ : Perm ι} {i l : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

lemma factors (hw : UnitLaw (markWeight α (ι:=ι))) (π : Perm ι) (A : ι → ι → Prop)
    (e : Map ι k r) :
    chance (markWeight α) (fun U => Allows π A U e) = α^r * mark (Valid π A e) := by
  have he (U : Finset ι) : mark (Allows π A U e) =
      mark (∀ i, first e i ∈ U) * mark (Valid π A e) := by
    rw [Allows,mark_and,mul_comm]
  unfold chance
  simp only [he,avg_right]
  exact congrArg (· * mark (Valid π A e)) (all_chosen hw _)

lemma weight (hw : UnitLaw (markWeight α (ι:=ι))) (π : Perm ι) (k r : ℕ)
    (A : ι → ι → Prop) :
    (r ! : ℝ) * chance (markWeight α) (fun U => r ≤ (counted π k A U).card) ≤
      α^r * ∑ e : Map ι k r, mark (Valid π A e) := by
  have ht := hw.mono (unordered π k r A)
  rw [avg_left,avg_sum _ _ (fun e U => mark (Allows π A U e))] at ht
  rw [Finset.mul_sum]
  exact ht.trans_eq (sum_congr rfl fun e _ => factors hw π A e)

def flag (p : Prop) : ℝ≥0∞ := if p then 1 else 0

lemma flag_eq (p : Prop) : ENNReal.ofReal (mark p) = flag p := by
  unfold flag mark;split <;>simp

lemma cost (ha : 0 ≤ α) (ha' : α ≤ 1) (π : Perm ι) (k r : ℕ)
    (A : ι → ι → Prop) :
    (r ! : ℝ≥0∞) * ENNReal.ofReal (chance (markWeight α) (fun U => r ≤ (counted π k A U).card)) ≤
      (ENNReal.ofReal α)^r * ∑ e : Map ι k r, flag (Valid π A e) := by
  have h := ENNReal.ofReal_le_ofReal (weight (law ha ha') π k r A)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (pow_nonneg ha _),ENNReal.ofReal_pow ha,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mark_nn _)] at h
  simpa only [flag_eq] using h

end Bulk.Deck
