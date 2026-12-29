module

public import Bulk.GapOne

/-! # A contact forces a displacement from the closer time boundary -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory Set Classical DefectBound
open scoped ENNReal
open Unfold
variable {v : Space → ℝ≥0∞} {L h s t u ζ δ B ρ : ℝ} {m n j : ℕ} {a a' z z' : Space}


open Choice

lemma reach (hv : IsRepulsive v) (hr : ∀ x, ζ/2 < ‖x‖ → v x = 0)
    (L : ℝ) (x : Space) (hx : ζ/2 < torusNorm L x) : pairValue v L x = 0 := by
  rw [pairValue_eq hv.even]
  simp only [fun u => hr _ (hx.trans_le (torusNorm_le L x u)),tsum_zero]

lemma near_pair {x y : Space} (hxy : torusNorm L (y-x) ≤ ζ/2)
    (ha : ζ < torusNorm L (a-a')) : ζ/4 ≤ ‖y-a‖ ∨ ζ/4 ≤ ‖x-a'‖ := by
  have he : torusNorm L (a-a') ≤ torusNorm L (y-x) + (‖y-a‖ + ‖x-a'‖) := by
    rw [show a-a'=y-x + (-(y-a)+(x-a')) by abel]
    refine (torusNorm_triangle L _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans_eq ?_))
    rw [norm_neg]
  by_contra! h
  linarith [h.1,h.2]

lemma cover (hv : IsRepulsive v) (hr : ∀ x, ζ/2 < ‖x‖ → v x = 0)
    (ha : ζ < torusNorm L (a-a')) (hz : ζ < torusNorm L (z-z'))
    {x y : Space} (hy : ‖y-a‖ ≤ 10*s) (hx : ‖x-a'‖ ≤ 10*s) (t u : ℝ) :
    pairValue v L (y-x) ≤ fee v L s t u ζ a z x y + fee v L s t u ζ a' z' y x := by
  by_cases h : ζ/2 < torusNorm L (y-x)
  · rw [reach hv hr L _ h]; exact zero_le
  have he : far t u ζ a z y ∨ far t u ζ a' z' x := by
    by_cases ht : t ≤ u
    · simp only [far,if_pos ht]
      exact near_pair (le_of_not_gt h) ha
    · simp only [far,if_neg ht]
      rw [norm_sub_rev z y,norm_sub_rev z' x]
      exact near_pair (le_of_not_gt h) hz
  rcases he with he|he
  · rw [fee,if_pos ⟨hy,he⟩]; exact le_self_add
  refine le_trans ?_ le_add_self
  rw [fee,if_pos ⟨hx,he⟩,← pairValue_neg v L (x-y),neg_sub]

abbrev Path (j : ℕ) := Fin (j+1) → Space

def cost (v : Space → ℝ≥0∞) (L s h ζ : ℝ) (a z : Space) (w w' : Path j) :=
  ∑ i, ENNReal.ofReal h * toll v L s h ζ a z i (w' i) (w i)

lemma meas_cost (hv : Measurable v) (L s h ζ : ℝ) (a z : Space) :
    Measurable (Function.uncurry (cost (j:=j) v L s h ζ a z)) := by
  unfold Function.uncurry cost
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact Measurable.const_mul
    (meas_fee (x:=fun p : Path j × Path j => p.2 i) (y:=fun p => p.1 i)
      hv L s ((i:ℕ)*h) (((j+1:ℝ)-(i:ℕ))*h) ζ a z (by fun_prop) (by fun_prop)) (ENNReal.ofReal h)

lemma defect_le (hv : IsRepulsive v) (hr : ∀ x, ζ/2 < ‖x‖ → v x = 0)
    (ha : ζ < torusNorm L (a-a')) (hz : ζ < torusNorm L (z-z')) (hh : 0 < h)
    {w w' : Path j} (hw : w 0 = a) (hw' : w' 0 = a') (m : ℕ) (s : ℝ) :
    {y : Path j | Confined (10*s) w ∧ Confined (10*s) y}.indicator (fun y =>
      ENNReal.ofReal (1 - Real.exp (-legEnergy v L h m w y))) w' ≤
      cost v L s h ζ a z w w' + cost v L s h ζ a' z' w' w := by
  by_cases he : Confined (10*s) w ∧ Confined (10*s) w'
  · rw [indicator_of_mem (show w' ∈ {y : Path j | Confined (10*s) w ∧ Confined (10*s) y} from he)]
    refine le_trans (ENNReal.ofReal_le_ofReal (show 1-Real.exp (-legEnergy v L h m w w') ≤
      legEnergy v L h m w w' by linarith [Real.add_one_le_exp (-legEnergy v L h m w w')])) ?_
    unfold legEnergy cost
    rw [ENNReal.ofReal_mul hh.le,ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
      Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add]
    have hy : ‖w i-a‖ ≤ 10*s := hw ▸ he.1 i
    have hx : ‖w' i-a'‖ ≤ 10*s := hw' ▸ he.2 i
    exact mul_le_mul_right (ENNReal.ofReal_toReal_le.trans
      ((min_le_left _ _).trans (cover hv hr ha hz hy hx _ _))) _
  rw [indicator_of_notMem (show w' ∉ {y : Path j | Confined (10*s) w ∧ Confined (10*s) y} from he)]
  exact zero_le

end Bulk.Gap
