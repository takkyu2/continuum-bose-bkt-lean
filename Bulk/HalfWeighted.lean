module

public import Bulk.HalfSelect

/-! # Uniform bound for one colour assignment -/

@[expose] public section
noncomputable section
open Equiv Finset
open scoped ENNReal
namespace Bulk.Half
open Wire
variable {ι V : Type} [Fintype ι] [DecidableEq V]

def prob (v : ι → V) (i j : ι) := ENNReal.ofReal (pick v i j)

lemma row (v : ι → V) (i : ι) : ∑ j, prob v i j = 1 := by
  unfold prob
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => pick_nn _ _ _,pick_sum,ENNReal.ofReal_one]

lemma column (v : ι → V) (j : ι) : ∑ i, prob v i j = 1 := by
  unfold prob
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => pick_nn _ _ _,pick_col,ENNReal.ofReal_one]

lemma diag_le [Fintype V] (v : ι → V) :
    ∑ i, prob v i i ≤ (Fintype.card V : ℝ≥0∞) := by
  unfold prob
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => pick_nn _ _ _,← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (diag v)

lemma row_sum (v : ι → V) (f : ι → ℝ≥0∞) :
    ∑ i, ∑ j, prob v i j * f i = ∑ i, f i := by simp_rw [← sum_mul,row,one_mul]

lemma column_sum (v : ι → V) (f : ι → ℝ≥0∞) :
    ∑ i, ∑ j, prob v i j * f j = ∑ j, f j := by
  rw [sum_comm]; simp_rw [← sum_mul,column,one_mul]

lemma const_sum (v : ι → V) (z : ℝ≥0∞) :
    ∑ i, ∑ j, prob v i j * z = Fintype.card ι * z := by
  simpa using row_sum v (fun _ => z)

variable [DecidableEq ι]

lemma diag_sum [Fintype V] (v : ι → V) (z : ℝ≥0∞) :
    ∑ i, ∑ j, prob v i j * (if i = j then z else 0) ≤ Fintype.card V * z := by
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,← sum_mul]
  exact mul_le_mul_left (diag_le v) _

lemma weighted [Fintype V] (v : ι → V) (w : Perm ι → ℝ≥0∞) (D : ι → Perm ι → ℝ≥0∞)
    (hD : ∀ i π, w π ≤ D i π)
    (he : ∀ i j, v i = v j → i ≠ j → ∀ π, 4 * w π ≤ w (π * swap i j) + 2 * D i π + D j π) :
    2 * (∑ i, ∑ j, prob v i j * Selected w i j) +
      3 * Fintype.card ι * (∑ π, w π) ≤
      (Fintype.card ι + Fintype.card V : ℝ≥0∞) * (∑ π, w π) +
      3 * ∑ i, ∑ π, D i π := by
  let z := ∑ π, w π
  let d i := ∑ π, D i π
  have h (i j : ι) :
      prob v i j * (2 * Selected w i j + 3 * z) ≤
      prob v i j * (z + (if i = j then z else 0) + 2 * d i + d j) := by
    by_cases e : v i = v j
    · exact mul_le_mul_right (selected_sum w D hD i j (he i j e)) _
    simp [prob,pick,e]
  have hw := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j
  simp only [mul_add,sum_add_distrib,mul_left_comm (prob _ _ _) 2,← mul_sum, const_sum v,
    row_sum v d, column_sum v d] at hw
  refine le_trans ?_ (hw.trans ?_)
  · apply le_of_eq
    unfold z
    ring
  refine le_trans (add_le_add (add_le_add (add_le_add le_rfl (diag_sum v z)) le_rfl) le_rfl) ?_
  dsimp [d,z]
  exact le_of_eq (by ring)

variable {n : ℕ}

lemma sample_total (v : Fin (n+1) → V) (w : Perm (Fin (n+1)) → ℝ≥0∞) :
    n * (∑ π, ENNReal.ofReal (fraction π) * w π) ≤
      ∑ i, ∑ j, prob v i j * Selected w i j := by
  have h (π : Perm (Fin (n+1))) :
      n * (ENNReal.ofReal (fraction π) * w π) ≤
        ∑ i, ∑ j, prob v i j * (ENNReal.ofReal (hit π i j) * w π) := by
    have he := ENNReal.ofReal_le_ofReal (sample_le v π)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (pick_nn _ _ _) (hit_mem _ _ _).1)] at he
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      mul_nonneg (pick_nn v _ j) (hit_mem π _ j).1),
      ENNReal.ofReal_mul (pick_nn v _ _)] at he
    simpa only [sum_mul,mul_assoc,prob] using mul_le_mul_left he (w π)
  rw [mul_sum]
  refine (sum_le_sum fun π _ => h π).trans (le_of_eq ?_)
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm

end Bulk.Half
