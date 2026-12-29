module

public import Bulk.RibbonFlow
public import Bulk.RibbonVolume

/-! # The normalized periodic heat flow on the actual time grid at temperature one -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open scoped ENNReal NNReal
open LoopBounds

variable {L : ℝ} {j : ℕ} {v : Space → ℝ≥0∞}

def dt (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
lemma dt_pos (j : ℕ) : 0 < dt j := by unfold dt; positivity
lemma dt_time (j : ℕ) : ((j:ℝ)+1) * dt j = 1 := by
  unfold dt
  rw [mul_one_div,div_self (by positivity)]

def raw (L : ℝ) (j : ℕ) (t : ℝ≥0) (x y : Leg j) :=
  LoopBounds.arc L (dt j) (dt j + t) (y 0) x

def line (L : ℝ) (j : ℕ) (t : ℝ≥0) (x y : Leg j) :=
  vol (cellLegs L j) * (raw L j t x y).toReal

lemma raw_fin (hL : 0 < L) (t : ℝ≥0) (x y : Leg j) : raw L j t x y ≠ ⊤ :=
  real_arc hL (dt_pos _) (add_pos_of_pos_of_nonneg (dt_pos _) t.2) _ _

lemma line_nn (L : ℝ) (j : ℕ) (t : ℝ≥0) (x y : Leg j) : 0 ≤ line L j t x y :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma line_nice (hL : 0 < L) (j : ℕ) (t : ℝ≥0) : Nice (Function.uncurry (line L j t)) := by
  have hd := dt_pos j
  have ht : 0 < dt j + t := by positivity
  refine Nice.of_nn (by unfold Function.uncurry line raw; fun_prop) (fun X => line_nn _ _ _ _ _)
    (C:=vol (cellLegs L j) * (pheat L (dt j) 0 ^ j * pheat L (dt j+t) 0).toReal) ?_
  intro X
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (pheat_ne_top hL hd _))
    (pheat_ne_top hL ht _)) (mul_le_mul' (inner_le hL hd _) (hop_le hL ht _ _))

lemma raw_join (hL : 0 < L) (t s : ℝ≥0) (x z : Leg j) :
    ∫⁻ y, raw L j t x y * raw L j s y z ∂cellLegs L j = raw L j (t+s+1) x z := by
  have hd := dt_pos j
  have he : dt j + ((t+s+1:ℝ≥0):ℝ) = dt j + t + (j * dt j + (dt j + s)) := by
    push_cast
    linarith [dt_time j]
  unfold raw
  simp_rw [show ∀ y : Leg j, LoopBounds.arc L (dt j) (dt j+t) (y 0) x =
    LoopBounds.inner L (dt j) x * hop L (dt j+t) (x (Fin.last j)) (y 0) from fun _ => rfl,
    mul_assoc]
  rw [lintegral_const_mul _ (by fun_prop),lintegral_hop_mul_arc hL hd (by positivity) (by positivity),
    he]
  rfl

lemma line_join (hL : 0 < L) (t s : ℝ≥0) (x z : Leg j) :
    (∫ y, line L j t x y * line L j s y z ∂normalize (cellLegs L j)) =
      line L j (t+s+1) x z := by
  have he (y : Leg j) : line L j t x y * line L j s y z =
      vol (cellLegs L j) * (vol (cellLegs L j) * (raw L j t x y * raw L j s y z).toReal) := by
    rw [ENNReal.toReal_mul,line,line]; ring
  simp_rw [he]
  rw [integral_vol _ (legs_pos hL _) (legs_fin hL _),integral_const_mul,
    integral_toReal (by unfold raw; fun_prop) (.of_forall (fun y => (ENNReal.mul_ne_top
      (raw_fin hL t x y) (raw_fin hL s y z)).lt_top)),raw_join hL]
  rfl

lemma line_self (hL : 0 < L) (j : ℕ) (t : ℝ≥0) :
    (∫ x : Leg j, line L j t x x ∂normalize (cellLegs L j)) =
      (ENNReal.ofReal (L^3)*pheat L (1+t) 0).toReal := by
  have hd := dt_pos j
  unfold line
  rw [integral_vol _ (legs_pos hL _) (legs_fin hL _),
    integral_toReal (by unfold raw; fun_prop) (.of_forall (fun x => (raw_fin hL t x x).lt_top))]
  unfold raw
  rw [lintegral_arc_self hL hd (by positivity),show j * dt j + (dt j+t) = 1+(t:ℝ) by
    linarith [dt_time j]]

def heatFlow (hv : Measurable v) (hL : 0 < L) (m j : ℕ) : Flow (Leg j) where
  law := normalize (cellLegs L j)
  prob := prob _ (legs_pos hL _) (legs_fin hL _)
  link := line L j
  nn := line_nn L j
  nice := line_nice hL j
  join := line_join hL
  close t s ht := by
    rw [line_self hL,line_self hL]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (pheat_ne_top hL (by positivity) _)) (mul_le_mul_right
        (pheat_zero_anti hL (by positivity) (add_le_add le_rfl (NNReal.coe_le_coe.mpr ht))) _)
  E := legEnergy v L (dt j) m
  nonneg := legEnergy_nonneg _ _ (dt_pos _).le _
  measurable := measurable_legEnergy hv _ _ _ _

end Bulk.Ribbon
