module

public import Gas.Rates
public import Gas.ReportTail
public import BoseGas2D.Planar.OpenMask

/-! # Uniform costs at inverse observation number -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace BoseGas2D.Planar

open ScaleState Rates

def loadFactor (C : ℝ) := 288*C^2*Lr^2

theorem loadFactor_pos {C : ℝ} (h : 0 < C) : 0 < loadFactor C := by
  rw [loadFactor,Lr_eq]
  positivity

lemma scaled_budget {C : ℝ} (hc : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ShellBudget C (loadFactor C * step m) (√(step m)) (step m ^ 10) (step m ^ 4) := by
  have hr : 0 < Lr := by rw [Lr_eq]; norm_num
  have hh := hiddenConst_pos
  have ht := moveConst_pos
  have hd : (0:ℝ) < cellDegree := by unfold cellDegree; positivity
  let Z := 72 / (200*hiddenConst)
  let B := 4 * (cellDegree:ℝ)^2 / Z
  let D := 2 * (200 * (Lr * 1024) ^ 2 * moveConst) / loadFactor C
  have hZ : 0 < Z := by unfold Z; positivity
  have hB : 0 < B := by unfold B; positivity
  have hA := loadFactor_pos hc
  have hD : 0 < D := by unfold D; positivity
  filter_upwards [positive,
    gap (show 1 < 10 by decide) (show (0:ℝ)<1/4 by norm_num),
    gap (show 3 < 10 by decide) (show (0:ℝ)<(1/24)^2 by norm_num),
    gap (show 1 < 4 by decide) (show 0 < Z / (4*cellDegree) / moveConst by positivity),
    gap (show 3 < 4 by decide) (show 0 < Z / moveConst * (1 / (24*B))^2 by positivity),
    gap (show 1 < 4 by decide) (show 0 < 1 / (24*D) by positivity)]
    with m hm hp₁ hp₂ h₁ h₂ h₃
  have hz : loadFactor C * step m / 4 / (72 * C ^ 2 * Lr ^ 2) = step m := by
    unfold loadFactor
    field_simp
    ring
  have hζ : loadFactor C * step m / 4 / (200 * hiddenConst * C ^ 2 * Lr ^ 2) =
      Z * step m := by
    unfold loadFactor Z
    field_simp
    ring
  unfold ShellBudget
  rw [hz,hζ]
  refine ⟨(Real.sq_sqrt hm.le).le,le_min (hp₁.trans_eq (by ring)) (hp₂.trans_eq (by ring)),
    le_min (h₁.trans_eq (by ring)) (le_min (h₂.trans_eq ?_) (h₃.trans_eq ?_))⟩
  · unfold B
    field_simp
  · unfold D
    field_simp

lemma first_error {m : ℕ} [NeZero m] {n : ℕ} [NeZero n] (h : 4 * Real.exp (-((m:ℝ)/1152)) ≤ step m ^ 10)
    (u : Mask n) (e : Edge n) :
    (errorMeasure (Currents.reportError m) u).real {ξ | 1/64 ≤ ξ e ^ 2} ≤
        64 * (step m ^ 10 + if u e then 1 else 0) := by
  have hp := (Currents.errorLaw_report (n := n) m (σ := √(3/(4*(m:ℝ))))
    (Real.sq_sqrt (by positivity)).ge).isProb u
  have hv := measurePreserving_eval (fun i => Currents.reportError m i (u i)) e
  have ht : MeasurableSet {s : ℝ | 1/64 ≤ s^2} :=
    measurableSet_le measurable_const (measurable_id.pow_const 2)
  have he : (errorMeasure (Currents.reportError m) u).real {ξ | 1/64 ≤ ξ e ^ 2} =
      (Currents.reportError m e (u e)).real {s | 1/64 ≤ s^2} := by
    simp only [Measure.real_def]
    exact congrArg ENNReal.toReal (hv.measure_preimage ht.nullMeasurableSet)
  rw [he]
  cases u e
  · have hy : (Currents.reportError m e false).real {s | 1/64 ≤ s^2} ≤ step m ^ 10 :=
      (Currents.report_tail m).trans h
    simp only [Bool.false_eq_true, ite_false]
    linarith [show 0 ≤ step m ^ 10 by positivity]
  · have : IsProbabilityMeasure (Currents.reportError m e true) := (Currents.turnLaw_lift m true).1
    have hy : (Currents.reportError m e true).real {s | 1/64 ≤ s^2} ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    simp only [ite_true]
    linarith [show 0 ≤ step m ^ 10 by positivity]

theorem scaled_marks :
    ∃ η : ℝ, η < 1/2 ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ i (x : Vertex n),
      HasCost (step m ^ 10) (fun u => (states (Currents.reportError m) η i).markCost
        (Currents.reportError m) u x) (step m ^ 4 / (scale i : ℝ) ^ 50) := by
  obtain ⟨η,hη,hη2,E,hE,hi⟩ := propagate_small 50 (by norm_num)
  refine ⟨η,hη2,?_⟩
  filter_upwards [positive,vanishes (show 0 < 4 by decide) hE,below (half_pos hE),
    vanishes (show 0 < 10 by decide) (half_pos hE),
    exponential (show (0:ℝ)<1/1152 by norm_num) (show (0:ℝ)<4 by norm_num) 10,
    gap (show 8 < 10 by decide) (show (0:ℝ)<(1/4^50)^2 / (2*15488) by positivity)]
    with m hm hm1 hm2 hm3 ht hh
  intro _ n _ hn
  have hv : 3/(4*(m:ℝ)) ≤ (√(step m))^2 := by
    rw [Real.sq_sqrt hm.le,step]
    have : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    field_simp
    norm_num
  have hl := Currents.errorLaw_report (n := n) m hv
  rw [show (1:ℝ)/1152*m = (m:ℝ)/1152 by ring] at ht
  have h0 : (√(step m))^2 + step m ^ 10 ≤ E := by rw [Real.sq_sqrt hm.le]; linarith
  refine hi _ (by positivity) hm1 n hn _ _ hl _ (by positivity) h0 fun x => ?_
  refine initial_from_tail hl (by positivity) (by positivity) (pow_nonneg hm.le 10)
    (first_error ht) ?_ x
  linarith only [hh]

end BoseGas2D.Planar
