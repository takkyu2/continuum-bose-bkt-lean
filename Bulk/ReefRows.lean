module

public import Bulk.ReefTrail

/-! # Every label on a long cycle is counted exactly once per position -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open Finset
open scoped ENNReal Nat
variable {ι : Type} [DecidableEq ι] {π τ : Perm ι} {i : ι} {n k j : ℕ}

variable [Fintype ι]

def longRows (π : Perm ι) (k : ℕ) := univ.filter fun i => fullTrail π k i

lemma mem_rows (π : Perm ι) (k : ℕ) (i : ι) : i ∈ longRows π k ↔ fullTrail π k i := by
  simp [longRows]

lemma rows_pow (π : Perm ι) (k j : ℕ) (i : ι) :
    i ∈ longRows π k ↔ (π^j) i ∈ longRows π k := by
  have he (l : ι) : (π^j) (π l) = π ((π^j) l) := by
    rw [← Perm.mul_apply,← Perm.mul_apply,← pow_succ,← pow_succ']
  rw [mem_rows,mem_rows,fullTrail_map _ he]

lemma sum_over_trail (π : Perm ι) (k : ℕ) {i : ι} (hi : i ∈ longRows π k)
    (f : ι → ℝ≥0∞) :
    ∑ l ∈ trail π i k, f l = ∑ r ∈ range k, f ((π^r) i) := by
  have h := (mem_rows _ _ _).mp hi
  unfold fullTrail trail at h
  rw [trail,sum_image]
  exact card_image_iff.mp (h.trans (card_range _).symm)

lemma sum_rows (π : Perm ι) (k : ℕ) (f : ι → ℝ≥0∞) :
    ∑ i ∈ longRows π k, ∑ l ∈ trail π i k, f l =
      (k:ℝ≥0∞) * ∑ i ∈ longRows π k, f i := by
  rw [sum_congr rfl (fun i hi => sum_over_trail π k hi f),sum_comm]
  have he (r : ℕ) : ∑ i ∈ longRows π k, f ((π^r) i) = ∑ i ∈ longRows π k, f i :=
    sum_equiv (π^r) (rows_pow π k r) (fun _ _ => rfl)
  simp_rw [he]
  rw [sum_const,card_range,nsmul_eq_mul]

lemma fee_sum (π : Perm ι) (k : ℕ) :
    (∑ i, fee π k i) = (Fintype.card ι:ℝ≥0∞) + (((longRows π k)ᶜ).card:ℝ≥0∞) := by
  have he (i : ι) : fee π k i = (1:ℝ≥0∞) + if i ∈ (longRows π k)ᶜ then 1 else 0 := by
    simp only [fee,mem_compl,mem_rows]
    split <;> rename_i h <;> simp [h,one_add_one_eq_two]
  simp only [he,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_filter,
    filter_mem_eq_inter,univ_inter,mul_one]

end Bulk.Reef
