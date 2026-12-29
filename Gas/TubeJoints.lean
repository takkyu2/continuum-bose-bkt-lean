module

public import Gas.TubeStarts
import BoseGas2D.Gas.ArmExpansionTools
import BoseGas2D.Gas.ChoiceTorus
import BoseGas2D.Gas.SurviveIsPiece
import BoseGas2D.Gas.IdealRegionForm

/-! # Positive volume for all intermediate joints on the torus -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Tube
open Disk LoopBounds Bath

variable {j k : ℕ} {L t B b : ℝ} {x : Plane}

def near (L : ℝ) (c : Plane) := (unitDisk L c).indicator (1 : Plane → ℝ≥0∞)

lemma near_one {c a : Plane} (h : torusNorm L (a-c) ≤ 1) : near L c a = 1 :=
  indicator_of_mem (show a ∈ unitDisk L c from h) _

theorem area (hL : 1 ≤ L) (c : Plane) :
    ENNReal.ofReal (1/4) ≤ ∫⁻ y in cell L, near L c y := by
  have hL0 := one_pos.trans_le hL
  have hp : LoopBounds.Periodic L (near L 0) := by
    intro u y
    simp only [near,indicator,unitDisk,mem_setOf_eq,sub_zero,Unfold.torusNorm_add_period, Pi.one_apply]
  have he : (∫⁻ y in cell L, near L c y) = ∫⁻ y in cell L, near L 0 y := by
    refine Eq.trans ?_ (IdealRegion.lintegral_cell_add hL0
      (measurable_indicator_unitDisk L 0) hp (-c))
    refine lintegral_congr fun y => ?_
    simp only [near,indicator,unitDisk,mem_setOf_eq,sub_zero,sub_eq_add_neg,neg_zero,add_zero,Pi.one_apply]
  rw [he]
  have hw : (∫⁻ _y in cell (1/2), (1:ℝ≥0∞)) = ENNReal.ofReal (1/4) := by
    rw [setLIntegral_const, one_mul, volume_cell (by norm_num : (0:ℝ)<1/2)]
    norm_num
  rw [← hw]
  refine le_trans ?_ (lintegral_mono_set (Choice.cell_mono (by linarith : 1/2 ≤ L)))
  refine lintegral_mono_ae ((ae_restrict_mem (measurableSet_cell _)).mono fun y hy => ?_)
  refine le_of_eq (near_one ?_).symm
  rw [sub_zero]
  exact (Survive.torusNorm_le_norm _ _).trans (by nlinarith [norm_sq_le_of_mem_cell hy])

theorem joint_area (hL : 1 ≤ L) {C : Fin (k+1) → Plane} (h₀ : C 0 = x) :
    ENNReal.ofReal (1/4)^(k+1) ≤
      ∫⁻ X, ∏ i, near L (C i) (X i) ∂Measure.pi (initial x L) := by
  have hm (i : Fin (k+1)) : Measurable (near L (C i)) := measurable_indicator_unitDisk _ _
  have he : ENNReal.ofReal (1/4)^(k+1) = ∏ _i : Fin (k+1), ENNReal.ofReal (1/4) := by simp
  rw [ArmExpansion.lintegral_fin_prod _ hm,he]
  refine Finset.prod_le_prod' fun i _ => ?_
  by_cases hi : i = 0
  · subst i
    rw [initial,LoopChain.mark,if_pos rfl,lintegral_dirac' _ (hm _),h₀,near_one]
    · exact ENNReal.ofReal_le_one.mpr (by norm_num)
    · rw [sub_self]
      exact (Survive.torusNorm_le_norm _ _).trans (by simp)
  · rw [initial,LoopChain.mark,if_neg hi]
    exact area hL _

lemma joint_floor (hL : 1 ≤ L) {C : Fin (k+1) → Plane} (h₀ : C 0 = x)
    {F : Paths j (k+1) → ℝ≥0∞} (hm : Measurable F) (hb : 0 ≤ b)
    (hh : ∀ X, X 0 = x → Fits L C X →
      ENNReal.ofReal b ≤ ∫⁻ v, F v ∂Measure.pi fun i => startLegs (X i) j) :
    ENNReal.ofReal (1/4)^(k+1) * ENNReal.ofReal b ≤
      ∫⁻ v, F v ∂Measure.pi (marked x L j) := by
  rw [starts x L hm]
  refine (mul_le_mul_left (joint_area hL h₀) _).trans ?_
  have hm' : Measurable fun X : Fin (k+1) → Plane => ∏ i, near L (C i) (X i) :=
    Finset.measurable_fun_prod _ fun i _ => (measurable_indicator_unitDisk _ _).comp (measurable_pi_apply i)
  rw [← lintegral_mul_const _ hm']
  refine lintegral_mono_ae ((ae_initial x L).mono fun X hx => ?_)
  by_cases hf : Fits L C X
  · rw [Finset.prod_eq_one (fun i _ => near_one (hf i)),one_mul]
    exact hh X hx hf
  · unfold Fits at hf
    push Not at hf
    obtain ⟨i,hi⟩ := hf
    have hi' : near L (C i) (X i) = 0 :=
      indicator_of_notMem (show X i ∉ unitDisk L (C i) from not_le.mpr hi) _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi',zero_mul]
    exact bot_le

end BoseGas2D.Gas.Tube
