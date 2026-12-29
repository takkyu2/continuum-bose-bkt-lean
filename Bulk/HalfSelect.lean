module

public import Bulk.HalfClass

/-! # Sum over permutations, separating the diagonal samples -/

@[expose] public section
noncomputable section
open Equiv Finset
open scoped ENNReal
namespace Bulk.Half
open Wire
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma toggle_sum (w : Perm ι → ℝ≥0∞) {i j : ι} (hne : i ≠ j) :
    (∑ π, ENNReal.ofReal (hit π i j) * w π) +
      (∑ π, ENNReal.ofReal (hit π i j) * w (π * swap i j)) = ∑ π, w π := by
  rw [← Equiv.sum_comp (Equiv.mulRight (swap i j))
    (fun π => ENNReal.ofReal (hit π i j) * w (π * swap i j)),← sum_add_distrib]
  refine sum_congr rfl fun π _ => ?_
  simp only [Equiv.coe_mulRight,mul_assoc,swap_mul_self,mul_one,hit,toggle _ hne]
  by_cases h : π.SameCycle i j <;> simp [h]

def Selected (w : Perm ι → ℝ≥0∞) (i j : ι) : ℝ≥0∞ :=
  ∑ π, ENNReal.ofReal (hit π i j) * w π

lemma selected_sum (w : Perm ι → ℝ≥0∞) (D : ι → Perm ι → ℝ≥0∞)
    (hD : ∀ i π, w π ≤ D i π) (i j : ι)
    (he : i ≠ j → ∀ π, 4 * w π ≤ w (π * swap i j) + 2 * D i π + D j π) :
    2 * Selected w i j + 3 * ∑ π, w π ≤
      ((∑ π, w π) + (if i = j then ∑ π, w π else 0)) +
      2 * (∑ π, D i π) + ∑ π, D j π := by
  have hd (π : Perm ι) : 3 * w π ≤ 2 * D i π + D j π := by
    rw [show (3:ℝ≥0∞) = 2 + 1 by norm_num,add_mul,one_mul]
    exact add_le_add (mul_le_mul_right (hD i π) _) (hD j π)
  by_cases h : i = j
  · rw [ite_eq_left h,two_mul]
    have ht : Selected w i j ≤ ∑ π, w π := sum_le_sum fun π _ =>
      mul_le_of_le_one_left' <| by simpa using ENNReal.ofReal_le_ofReal (hit_mem π i j).2
    have hu := sum_le_sum (s:=univ) fun π _ => hd π
    rw [sum_add_distrib,← mul_sum,← mul_sum] at hu
    rw [add_assoc _ (2 * ∑ π, D i π)]
    exact add_le_add (add_le_add ht ht) hu
  have hh (π : Perm ι) :
      ENNReal.ofReal (hit π i j) * w π + 3 * w π ≤
      ENNReal.ofReal (hit π i j) * w (π * swap i j) + 2 * D i π + D j π := by
    by_cases hx : π.SameCycle i j
    · rw [hit,mark_true hx,ENNReal.ofReal_one,one_mul,one_mul]
      convert he h π using 1
      ring
    simpa [hit,hx] using hd π
  have hw := sum_le_sum (s:=univ) fun π _ => hh π
  simp only [sum_add_distrib,← mul_sum] at hw
  rw [ite_eq_right h,add_zero,two_mul,add_assoc]
  refine (add_le_add le_rfl hw).trans (le_of_eq ?_)
  rw [← add_assoc,← add_assoc,Selected,toggle_sum w h]

end Bulk.Half
