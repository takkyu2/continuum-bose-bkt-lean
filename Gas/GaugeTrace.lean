module

public import Gas.GaugeSteps

/-! # The reflected bound is exactly a doubled tilted trace -/

public section

open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Gauge
open RareArms Chessboard
open WaitLower (kp wt)

lemma leg {j : ℕ} (g : Plane → Plane → ℝ≥0∞) (w w' : Fin (j+1) → Plane) :
    stepLeg g w w' = legProd (fun _ => g) w w' := by
  unfold stepLeg legProd
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    have hk : ((k.castSucc : Fin (j+1)) : ℕ) < j := k.isLt
    rw [nextPoint,dite_eq_left hk]
    rfl
  · have hj : ¬((Fin.last j : Fin (j+1)) : ℕ) < j := by simp
    rw [nextPoint,dite_eq_right hj]

variable {v : ℝ → ℝ≥0∞} {L h : ℝ} {n m : ℕ} {f : Plane → ℝ}

lemma wt_sq {j : ℕ} (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (w : Fin n → Fin (j+1) → Plane) :
    (∏ k, wt v L h m (fun i => w i k) ^ 2) =
      ENNReal.ofReal (Real.exp (-(2*h) * ∑ k, energy v L m fun i => w i k)) := by
  rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [wt,← ENNReal.ofReal_pow (by positivity),← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem doubled (hv : Measurable v) (hL : 0 < L) (hh : 0 < h)
    (m n j : ℕ) (hf : Measurable f) :
    symTr (kp (bent hv L h m n hf * star (bent hv L h m n hf)) j) =
      tiltTrace L h n j (energy v L m) f := by
  have hm := measurable_two hL hh hf
  rw [bent_product hv hL hh,kp,symTr_steps (weight hv L h m n) (fun _ => hm),tiltTrace]
  congr 1
  simp_rw [← leg,wt_sq]
  simp only [links,Finset.sum_mul]
  rw [lintegral_finsetSum]
  · rfl
  · intro π _
    simp_rw [← wt_sq,leg]
    refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ =>
      measurable_legProd (fun _ => hm) (measurable_pi_apply _) (measurable_pi_apply _)) ?_
    exact Finset.measurable_fun_prod _ fun k _ =>
      ((weight hv L h m n).measurable.comp (by fun_prop)).pow_const 2

theorem line_le_tilt (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (m n p : ℕ) (hf : Measurable f) :
    (∫⁻ X, line (dyadicPow p (bent hv L h m n hf)) X ∂confM (boxM L) n) ≤
      tiltTrace L h n (2^p-1) (energy v L m) f := by
  rw [trace_line,← doubled hv hL hh m n _ hf,← power]
  exact reflect _ _

end BoseGas2D.Gas.Gauge
