module

public import Bulk.ScanRate

/-! # Varying the middle point of two successive segments -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

variable {f : Fee L r} {D p : ℝ}

def Fee.first (f : Fee L r) (D : ℝ) : Fee L r where
  cost w a _ := ∫⁻ y in ball (0:Space) D, f.cost w a (a+y)
  meas := by
    have hm : Measurable fun x : (Arm r × Space × Space) × Space =>
        f.cost x.1.1 x.1.2.1 (x.1.2.1 + x.2) :=
      f.meas.comp (f:=fun x : (Arm r × Space × Space) × Space => (x.1.1,x.1.2.1,x.1.2.1+x.2)) (by fun_prop)
    exact hm.lintegral_prod_right'
  per w a z u u' := by
    refine lintegral_congr fun y => ?_
    rw [add_right_comm, f.per]

def Fee.second (f : Fee L r) (D : ℝ) : Fee L r where
  cost w _ z := ∫⁻ y in ball (0:Space) D, f.cost w (z+y) z
  meas := by
    have hm : Measurable fun x : (Arm r × Space × Space) × Space =>
        f.cost x.1.1 (x.1.2.2 + x.2) x.1.2.2 :=
      f.meas.comp (f:=fun x : (Arm r × Space × Space) × Space => (x.1.1,x.1.2.2+x.2,x.1.2.2)) (by fun_prop)
    exact hm.lintegral_prod_right'
  per w a z u u' := by
    refine lintegral_congr fun y => ?_
    rw [add_right_comm, f.per]

lemma volume_zero (D : ℝ) : volume (ball (0:Space) D) = ENNReal.ofReal (Spread.vol D) :=
  (ENNReal.ofReal_toReal measure_ball_ne_top).symm

lemma volume_pos' (D : ℝ) : 0 ≤ Spread.vol D := ENNReal.toReal_nonneg

lemma Fee.Rate.first (hf : f.Rate p) (hp : 0 ≤ p) : (f.first D).Rate (p * Spread.vol D) := by
  intro w a z
  have hm : Measurable fun x : Space × Space => f.cost w (a+x.1) (a+x.1+x.2) :=
    f.meas.comp (f:=fun x : Space × Space => (w,a+x.1,a+x.1+x.2)) (by fun_prop)
  simp only [Fee.first]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _y in ball (0:Space) D, ENNReal.ofReal p := by
      refine lintegral_mono fun y => ?_
      dsimp only
      simp_rw [add_right_comm a _ y]
      exact hf w a (a+y)
    _ = _ := by rw [setLIntegral_const,volume_zero,ENNReal.ofReal_mul hp]

lemma Fee.Rate.second (hf : f.Rate p) (hp : 0 ≤ p) : (f.second D).Rate (p * Spread.vol D) := by
  intro w a z
  have hm : Measurable fun x : Space × Space => f.cost w (z+x.1+x.2) (z+x.1) :=
    f.meas.comp (f:=fun x : Space × Space => (w,z+x.1+x.2,z+x.1)) (by fun_prop)
  simp only [Fee.second]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _y in ball (0:Space) D, ENNReal.ofReal p := by
      refine lintegral_mono fun y => ?_
      dsimp only
      simp_rw [add_right_comm z _ y]
      exact hf w (z+y) z
    _ = _ := by rw [setLIntegral_const,volume_zero,ENNReal.ofReal_mul hp]

end Bulk.Scan
