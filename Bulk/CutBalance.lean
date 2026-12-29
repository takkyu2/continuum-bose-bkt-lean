module

public import Bulk.HalfWeighted

/-! # Paying a single transposition for a bounded test of the whole permutation -/

@[expose] public section
noncomputable section

open Equiv Finset
namespace Bulk.Half

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V] (v : ι → V)

def score (v : ι → V) (H : Perm ι → ι → ι → ℝ) (π : Perm ι) :=
  ∑ i, ∑ j, pick v i j * H π i j

def reverseScore (v : ι → V) (H : Perm ι → ι → ι → ℝ) (π : Perm ι) :=
  ∑ i, ∑ j, pick v i j * H (π * swap i j) i j

lemma reverse_total (H : Perm ι → ι → ι → ℝ) (w : Perm ι → ℝ) :
    ∑ π, (∑ i, ∑ j, pick v i j * (H π i j * w (π * swap i j))) =
      ∑ π, reverseScore v H π * w π := by
  simp only [reverseScore,sum_mul,mul_assoc]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun (π : Perm ι) i =>
    ∑ j, pick v i j * (H (π * swap i j) i j * w π))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun (π : Perm ι) j =>
    pick v i j * (H (π * swap i j) i j * w π))]
  refine sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight (swap i j))
    (fun π => pick v i j * (H π i j * w (π * swap i j)))]
  simp only [Equiv.coe_mulRight,mul_assoc,swap_mul_self,mul_one]

lemma pay_one (H : Perm ι → ι → ι → ℝ) (hH : ∀ π i j, 0 ≤ H π i j ∧ H π i j ≤ 1)
    (w : Perm ι → ℝ) (D : ι → Perm ι → ℝ)
    (hD : ∀ i π, w π ≤ D i π)
    (he : ∀ i j, v i = v j → i ≠ j → ∀ π, 4 * w π ≤ w (π * swap i j) + 2 * D i π + D j π)
    (π : Perm ι) :
    score v H π * w π + 3 * Fintype.card ι * w π ≤
      (∑ i, ∑ j, pick v i j * (H π i j * w (π * swap i j))) + 3 * ∑ i, D i π := by
  have h (i j : ι) :
      pick v i j * (H π i j * w π + 3 * w π) ≤
      pick v i j * (H π i j * w (π * swap i j) + (2 * D i π + D j π)) := by
    by_cases hc : v i = v j
    · apply mul_le_mul_of_nonneg_left _ (pick_nn _ _ _)
      have hh : 4 * w π ≤ w (π * swap i j) + 2 * D i π + D j π := by
        by_cases hu : i = j
        · subst j
          rw [show swap i i = (1 : Perm ι) from swap_self i,mul_one]
          linarith [hD i π]
        exact he i j hc hu π
      have hq : 3 * w π ≤ 2 * D i π + D j π := by linarith [hD i π,hD j π]
      have h₁ := (hH π i j).1
      have h₂ := sub_nonneg.mpr (hH π i j).2
      linear_combination H π i j * hh + (1-H π i j)*hq
    simp [pick,hc]
  have ht := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j
  have hp (f : ι → ℝ) : ∑ i, ∑ j, pick v i j * f i = ∑ i, f i := by
    simp_rw [← sum_mul,pick_sum,one_mul]
  have hq (f : ι → ℝ) : ∑ i, ∑ j, pick v i j * f j = ∑ j, f j := by
    rw [sum_comm]; simp_rw [← sum_mul,pick_col,one_mul]
  simp only [mul_add,sum_add_distrib,hp (fun i => 2 * D i π),hq (fun j => D j π),
    hp (fun _ => 3 * w π),sum_const,card_univ,nsmul_eq_mul,← mul_sum] at ht
  unfold score
  simp only [sum_mul,mul_assoc]
  linarith

lemma pay [Fintype V] (F : Perm ι → ℝ) (a : ℝ) (H : Perm ι → ι → ι → ℝ)
    (hH : ∀ π i j, 0 ≤ H π i j ∧ H π i j ≤ 1)
    (hs : ∀ π, F π + reverseScore v H π ≤ a + Fintype.card V + score v H π)
    (w : Perm ι → ℝ) (D : ι → Perm ι → ℝ)
    (hw : ∀ π, 0 ≤ w π) (hD : ∀ i π, w π ≤ D i π)
    (he : ∀ i j, v i = v j → i ≠ j → ∀ π, 4 * w π ≤ w (π * swap i j) + 2 * D i π + D j π) :
    (∑ π, F π * w π) + 3 * Fintype.card ι * (∑ π, w π) ≤
      (a + Fintype.card V) * (∑ π, w π) + 3 * ∑ i, ∑ π, D i π := by
  have h₁ := sum_le_sum (s:=univ) fun π _ => mul_le_mul_of_nonneg_right (hs π) (hw π)
  have h₂ := sum_le_sum (s:=univ) fun π _ => pay_one v H hH w D hD he π
  simp only [add_mul,sum_add_distrib,← mul_sum] at h₁
  rw [sum_add_distrib,sum_add_distrib,reverse_total v H w,← mul_sum,← mul_sum,
    sum_comm (s:=univ) (t:=univ) (f:=fun π i => D i π)] at h₂
  simp only [add_mul] at *
  linarith

end Bulk.Half
