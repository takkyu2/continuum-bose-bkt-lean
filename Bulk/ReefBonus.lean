module

public import Bulk.ReefGap
public import Bulk.ReefRows

/-! # Contribution of long and short first cycles at fixed endpoints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open Finset
open scoped ENNReal Nat
variable {ι : Type} [DecidableEq ι] {π τ : Perm ι} {i : ι} {n k j : ℕ}

variable [Fintype ι] {K : ℝ≥0∞} {Y f g : ι → ℝ≥0∞}

lemma on_long (π : Perm ι) (k : ℕ) (hK : K ≠ ∞) (he : ∀ i, f i = K + g i)
    (h : ∀ i, (∑ l ∈ trail π i k, f l) + 2*K ≤ (trail π i k).card*K + 2*Y i) :
    ((longRows π k).card:ℝ≥0∞) * K +
      (k * ∑ i ∈ longRows π k, g i) * ENNReal.ofReal (1/2) ≤
      ∑ i ∈ longRows π k, Y i := by
  have hl := sum_le_sum (s:=longRows π k) (fun i _ => half_credit (distribute hK he (h i)))
  rwa [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,sum_rows] at hl

lemma long_mass (π : Perm ι) (k : ℕ) (hK : K ≠ ∞) (he : ∀ i, f i = K + g i)
    (h : ∀ i, (∑ l ∈ trail π i k, f l) + 2*K ≤ (trail π i k).card*K + 2*Y i)
    (hy : ∀ i, K ≤ Y i) :
    (Fintype.card ι:ℝ≥0∞) * K +
      (k * ∑ i ∈ longRows π k, g i) * ENNReal.ofReal (1/2) ≤ ∑ i, Y i := by
  let S := longRows π k
  have hh : ((Sᶜ).card:ℝ≥0∞)*K ≤ ∑ i ∈ Sᶜ, Y i := by
    rw [← nsmul_eq_mul,← sum_const];exact sum_le_sum fun i _ => hy _
  have hm : (Fintype.card ι:ℝ≥0∞) = (S.card:ℝ≥0∞) + (Sᶜ).card := by
    exact_mod_cast (card_add_card_compl S).symm
  rw [hm,add_mul,add_right_comm,← sum_add_sum_compl S Y]
  exact add_le_add (on_long π k hK he h) hh

lemma paid_base (π : Perm ι) (k : ℕ) (hy : ∀ i, K ≤ Y i) :
    ((Fintype.card ι:ℝ≥0∞) + ((longRows π k)ᶜ).card)*K ≤ ∑ i, fee π k i * Y i := by
  rw [← fee_sum π k,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_right (hy _) _

end Bulk.Reef
