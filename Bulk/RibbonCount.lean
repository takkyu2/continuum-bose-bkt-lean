module

public import Bulk.RibbonDraw

/-! # A variance bound for the number of marked labels in any fixed set -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Ribbon
open Wire

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P C : Finset ι)

def amount (P C : Finset ι) (σ : Perm ι) := ((C ∩ draw P σ).card:ℝ)

lemma amount_avg : avg law (amount P C) = P.card * rate C := by
  unfold amount
  simp_rw [← inside_sum]
  rw [avg_sum law C (inside P)]
  simp_rw [inside_avg,sum_const,nsmul_eq_mul,rate]
  ring

lemma inside_mixed (i : ι) (hi : i ∈ C) :
    avg law (fun σ => inside P i σ * amount P C σ) ≤ rate P + C.card * rate P ^ 2 := by
  unfold amount
  simp_rw [← inside_sum,mul_sum]
  rw [avg_sum law C (fun j σ => inside P i σ * inside P j σ),← add_sum_erase _ _ hi]
  have h (σ : Perm ι) : inside P i σ * inside P i σ = inside P i σ := by
    unfold inside mark
    split <;> norm_num
  simp_rw [h,inside_avg]
  refine add_le_add le_rfl ((sum_le_sum (g:=fun _ => rate P^2) fun j hj =>
    pair_avg P (mem_erase.mp hj).1).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) (sq_nonneg _)

lemma amount_sq : avg law (fun σ => amount P C σ ^ 2) ≤ (P.card * rate C)^2 + P.card := by
  have he (σ) : (amount P C σ)^2 = ∑ i ∈ C, inside P i σ * amount P C σ := by
    rw [← sum_mul,inside_sum,sq]; rfl
  simp_rw [he]
  rw [avg_sum law C (fun i σ => inside P i σ * amount P C σ)]
  refine (sum_le_sum fun i hi => inside_mixed P C i hi).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have h : (C.card:ℝ)*rate P = P.card * rate C := by unfold rate; ring
  calc
    _ = (C.card*rate P)^2 + C.card * rate P := by ring
    _ ≤ _ := by rw [h]; gcongr; exact mul_le_of_le_one_right (by positivity) (rate_le C)

lemma amount_var : avg law (fun σ => (amount P C σ - P.card * rate C)^2) ≤ P.card := by
  simp_rw [sub_sq]
  rw [avg_add,avg_sub,avg_right,avg_left,amount_avg,unit.const]
  linarith [amount_sq P C]

lemma amount_dev {ε : ℝ} (he : 0 < ε) (hp : 1 ≤ ε^2*P.card) :
    avg law (fun σ => |amount P C σ - P.card * rate C|) ≤ ε * P.card := by
  let a := ε * P.card
  have ha : 0 < a := by
    have : (0:ℝ) < P.card := pos_of_mul_pos_right (one_pos.trans_le hp) (sq_nonneg _)
    unfold a
    positivity
  have h (x : ℝ) : 2*a*|x| ≤ x^2 + a^2 := by
    nlinarith [sq_abs x,sq_nonneg (|x|-a)]
  have hh := (unit (ι:=ι)).mono fun σ => h (amount P C σ - P.card * rate C)
  rw [avg_left,avg_add,unit.const] at hh
  have h₁ : (P.card:ℝ) ≤ a^2 := by
    unfold a
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) P.card)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  change _ ≤ 2*a*a
  linarith [amount_var P C]

end Bulk.Ribbon
