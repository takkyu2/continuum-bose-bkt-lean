module

public import Bulk.OrderApprox

/-! # Mass of short cycles as the lower tail of the actual tagged length -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

open Ewens (flat flat_unit)

lemma mass_cycle [Fintype ι] (π : Perm ι) (i : ι) :
    mass (orbit π) (orbit π i) = ((orbit π i).card:ℝ) / Fintype.card ι := by
  have h (j : ι) : mark (orbit π j = orbit π i) = hit π i j := by
    rw [hit,Ewens.same,show (orbit π j = orbit π i) = (orbit π i = orbit π j) from propext eq_comm]
  simp only [mass_eq,h,← mul_sum,Ewens.sum_hits,div_eq_inv_mul]

lemma block_avg [Fintype ι] [Fintype V] (o : ι → V) (f : V → ℝ) :
    ∑ C, mass o C * f C = avg (flat ι) (fun i => f (o i)) := by
  simp only [mass_eq,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (o i) (mem_univ _) (fun x _ h => by
    rw [mark_false (Ne.symm h),zero_mul,mul_zero]),mark_true rfl,one_mul]
  rfl

lemma short_eq (π : Perm (Fin (n+1))) (δ : ℝ) :
    short (orbit π) δ + (((n+1:ℕ):ℝ)⁻¹ * ∑ i, Pearl.tail δ
      (((orbit π i).card:ℝ)/((n+1:ℕ):ℝ))) = 1 := by
  unfold short
  rw [block_avg (orbit π) (fun C => mark (mass (orbit π) C ≤ δ))]
  have h (i : Fin (n+1)) : mark (mass (orbit π) (orbit π i) ≤ δ) +
      Pearl.tail δ (((orbit π i).card:ℝ)/((n+1:ℕ):ℝ)) = 1 := by
    rw [mass_cycle,Fintype.card_fin,Pearl.tail]
    split
    · rw [mark_false (not_le.mpr ‹_›),zero_add]
    rw [mark_true (le_of_not_gt ‹_›),add_zero]
  simp only [avg,flat,Fintype.card_fin,mul_sum,← sum_add_distrib,← mul_add,h]
  simp
  exact mul_inv_cancel₀ (by positivity)

lemma short_physical (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T) (n : ℕ) (δ : ℝ) :
    boseMean v L T (n+1) (fun π _ => short (orbit π) δ) +
      Pearl.mean v L T n (Pearl.tail δ) = 1 := by
  let f (i : ℕ) := Pearl.tail δ ((i:ℝ)/((n+1:ℕ):ℝ))
  have hf : ∀ i, 0 ≤ f i := by intro i;unfold f Pearl.tail;split <;> norm_num
  have h := Tag.all_labels (n:=n) hv hl ht hf
  have h1 : Pearl.mean v L T n (Pearl.tail δ) = boseMean v L T (n+1)
      (fun π _ => ((n+1:ℕ):ℝ)⁻¹ * ∑ i, f (orbit π i).card) := by
    rw [Tag.scale,h,inv_mul_cancel_left₀ (by positivity)]
    rfl
  rw [h1,← Tag.add]
  unfold f
  simp_rw [short_eq]
  exact Tag.mean_const hv hl ht _ _

end Bulk.PD
