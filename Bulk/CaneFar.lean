module

public import Bulk.ReedPay

/-! # The heat kernel from a small ball is dominated by a maximal and an averaged field -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cane
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Inlet
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space} {U V B K H : ℝ≥0∞}

def influence (L R : ℝ) (o y : Space) := max (disk L (4*R) o y) (mix L R o y)

def scale := 1 + 4/Inlet.unit

lemma scale_pos : 0 < scale := by
  have := Inlet.unit_pos
  unfold scale;positivity

lemma scale_unit : 4 ≤ scale * Inlet.unit := by
  have hu := Inlet.unit_pos
  rw [scale,add_mul,div_mul_cancel₀ _ hu.ne']
  linarith

lemma plane_far (ht : 0 < t) (hR : 0 < R) (hr : 8*t ≤ R^2)
    (hi : Inside L (2*R) o p) (he : ¬Inside L (4*R) o y) (u : Fin 3 → ℤ) :
    ENNReal.ofReal (Bulk.heat t (p-y+period L u)) ≤
      (ENNReal.ofReal scale * mix L R o y) *
        ENNReal.ofReal (Bulk.heat (2*t) (p-y+period L u)) := by
  let z := p-y+period L u
  have hi' : Inside L (2*R) o (p+period L u) := by
    rw [Inside,add_sub_right_comm,Choice.torusNorm_add_period]; exact hi
  have hm := mix_lower hR hi' he
  rw [add_sub_right_comm] at hm
  have hn : 4 * Real.exp (-(‖z‖^2/(8*t))) ≤
      scale * (Inlet.unit * Real.exp (-(‖z‖^2/R^2))) := by
    rw [← mul_assoc]
    refine mul_le_mul scale_unit (Real.exp_le_exp.mpr (neg_le_neg ?_))
      (Real.exp_pos _).le (le_trans (by norm_num) scale_unit)
    gcongr
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right hm _) _)
  have := Inlet.unit_pos
  rw [← ENNReal.ofReal_mul scale_pos.le,← ENNReal.ofReal_mul (by have := scale_pos; positivity)]
  exact ENNReal.ofReal_le_ofReal ((FreePaths.heat_le_of_far ht (norm_nonneg z) le_rfl).trans
    (mul_le_mul_of_nonneg_right hn (Unfold.heat_nonneg (by positivity) _)))

lemma spread (hL : 0 < L) (ht : 0 < t) (hR : 0 < R) (hr : 8*t ≤ R^2)
    (hi : Inside L (2*R) o p) (y : Space) :
    hop L t p y ≤ ENNReal.ofReal scale * pheat L t 0 * influence L R o y := by
  by_cases he : Inside L (4*R) o y
  · have hh : 1 ≤ influence L R o y := by
      unfold influence;rw [disk,if_pos he];exact le_max_left _ _
    have hs : 1 ≤ ENNReal.ofReal scale := by
      rw [ENNReal.one_le_ofReal,scale];have := Inlet.unit_pos; exact le_add_of_nonneg_right (by positivity)
    exact (hop_le hL ht _ _).trans ((show pheat L t 0 = 1*pheat L t 0*1 by simp).trans_le
      (mul_le_mul' (mul_le_mul_left hs _) hh))
  have hh : pheat L t (p-y) ≤ (ENNReal.ofReal scale * mix L R o y) * pheat L (2*t) (p-y) := by
    rw [pheat,pheat,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (plane_far ht hR hr hi he)
  rw [hop,pheat_sub_comm]
  exact hh.trans ((mul_le_mul' (mul_le_mul_right (le_max_right (disk L (4*R) o y) (mix L R o y)) _)
    ((pheat_le_zero hL (by positivity) _).trans (pheat_zero_anti hL ht (by linarith)))).trans_eq
      (by unfold influence; ring))

end Bulk.Cane
