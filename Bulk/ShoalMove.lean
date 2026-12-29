module

public import Bulk.ShoalCells

/-! # Cost of a free displacement in first moment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

lemma root_price (ht : 0 < t) (y : Space) :
    ‖y‖ ≤ 4*√t * Real.exp (‖y‖^2/(8*t)) := by
  have hr := Real.sqrt_pos.mpr ht
  apply le_of_mul_le_mul_left _ hr
  rw [← mul_assoc,show √t*(4*√t) = 4*t by nlinarith [Real.sq_sqrt ht.le]]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  rw [mul_add,show 4*t*(‖y‖^2/(8*t)) = ‖y‖^2/2 by field_simp;ring]
  nlinarith [sq_nonneg (‖y‖-√t),Real.sq_sqrt ht.le]

lemma movement (ht : 0 < t) (y : Space) :
    Bulk.heat t y * ‖y‖ ≤ 16*√t * Bulk.heat (2*t) y := by
  have h := FreePaths.heat_wider ht y
  have hp := Unfold.heat_nonneg ht y
  nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg t),
    mul_le_mul_of_nonneg_left (root_price ht y) hp]

lemma first_moment (ht : 0 < t) (hD : 0 < D) (o p : Space) :
    (∫⁻ y, walk t p y * charge D o y) ≤ charge D o p + ENNReal.ofReal (16*√t/D) := by
  let c := ENNReal.ofReal (16*√t/D)
  have h (y : Space) : walk t p y * charge D o y ≤
      walk t p y * charge D o p + c * walk (2*t) p y := by
    unfold walk charge c
    have h₀ := Unfold.heat_nonneg ht (y-p)
    have h₁ := Unfold.heat_nonneg (show 0 < 2*t by positivity) (y-p)
    rw [← ENNReal.ofReal_mul h₀,← ENNReal.ofReal_mul h₀,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,← add_div]
    apply div_le_div_of_nonneg_right _ hD.le
    linarith [movement ht (y-p),mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub y p o) h₀]
  refine (lintegral_mono h).trans_eq ?_
  have hm : Measurable fun y => walk t p y * charge D o p := by unfold walk;fun_prop
  rw [lintegral_add_left hm]
  unfold charge c
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,walk_int ht,walk_int (by positivity),
    mul_one,one_mul]

end Bulk.Shoal
