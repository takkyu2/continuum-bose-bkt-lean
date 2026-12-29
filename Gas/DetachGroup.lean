module

public import Gas.Mesh
import BoseGas2D.Gas.LoopChainTools
import BoseGas2D.Gas.LoopGasSplit
import BoseGas2D.Gas.UnfoldGrid

/-! # Detach any labelled group while preserving all interactions inside its complement -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam
open Unfold Cut

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {s h : ℝ}

def free (s : ℝ) (X Y : ι → Plane) := ENNReal.ofReal (freeKernel s X Y)

theorem free_meas (s : ℝ) : Measurable (Function.uncurry (free (ι := ι) s)) :=
  (Trotter.measurable_freeKernel _).ennreal_ofReal

theorem free_comp (hs : 0 < s) (hh : 0 < h) (X Y : ι → Plane) :
    ∫⁻ Q, free s X Q * free h Q Y = free (s+h) X Y := by
  unfold free
  rw [← Trotter.integral_freeKernel_mul hs hh,
    ofReal_integral_eq_lintegral_ofReal (Trotter.integrable_freeKernel_mul hs hh X Y)
      (Filter.Eventually.of_forall fun Q => mul_nonneg (freeKernel_nonneg hs _ _)
        (freeKernel_nonneg hh _ _))]
  simp_rw [ENNReal.ofReal_mul (freeKernel_nonneg hs _ _)]

namespace Mesh
variable [DecidableEq ι] [DecidableEq κ] (t : Mesh)

def G (l : ℕ) (X Y : ι → Plane) :=
  ENNReal.ofReal (gridKernel (energy t.v t.L t.m) t.step l X Y)

theorem G_meas (l : ℕ) : Measurable (Function.uncurry (t.G (ι := ι) l)) :=
  measurable_ofReal_gridKernel (measurable_energy t.hv t.L t.m) _ _

theorem G_step (l : ℕ) (X Y : ι → Plane) :
    t.G (l+1) X Y = ∫⁻ Q, t.G 0 X Q * t.G l Q Y :=
  ofReal_gridKernel_succ' (measurable_energy t.hv _ _) (energy_nonneg _ _ _) t.pos l X Y

theorem zero_detach (A B : ι → Plane) (X Y : κ → Plane) :
    t.G 0 (Sum.elim A X) (Sum.elim B Y) ≤ free t.step A B * t.G 0 X Y := by
  have h : energy t.v t.L t.m X ≤ energy t.v t.L t.m (Sum.elim A X) :=
    LoopChain.pairSum_inr_le (E := fun x y : Plane =>
      (min (t.v (torusNorm t.L (x-y))) t.m).toReal) (fun _ _ => ENNReal.toReal_nonneg)
      (Sum.elim A X)
  have he : freeKernel t.step (Sum.elim A X) (Sum.elim B Y) =
      freeKernel t.step A B * freeKernel t.step X Y := by simp [freeKernel,Fintype.prod_sum_type]
  unfold G free
  rw [ofReal_gridKernel_zero t.pos, ofReal_gridKernel_zero t.pos,he,
    ENNReal.ofReal_mul (freeKernel_nonneg t.pos _ _), mul_left_comm (ENNReal.ofReal (freeKernel _ _ _))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr t.pos.le)))) _

theorem detach (l : ℕ) (A B : ι → Plane) (X Y : κ → Plane) :
    t.G l (Sum.elim A X) (Sum.elim B Y) ≤
      free (((l:ℝ)+1)*t.step) A B * t.G l X Y := by
  induction l generalizing A X with
  | zero => simpa using t.zero_detach A B X Y
  | succ l ih =>
    have hp := t.pos
    have hm {α : Type} [Fintype α] [DecidableEq α] (U V : α → Plane) :
        Measurable fun Q => t.G 0 U Q * t.G l Q V :=
      (IsInvariantKernel.measurable_right (t.G_meas 0) U).mul
        (IsInvariantKernel.measurable_left (t.G_meas l) V)
    have hf : Measurable fun Q => free t.step A Q * free ((l+1)*t.step) Q B :=
      (IsInvariantKernel.measurable_right (free_meas _) A).mul
        (IsInvariantKernel.measurable_left (free_meas _) B)
    rw [t.G_step,volume_pi,lintegral_sum_type (hm _ _),t.G_step,Nat.cast_succ,
      show ((l : ℝ)+1+1)*t.step = t.step + (l+1)*t.step by ring,
      ← free_comp hp (by positivity), ← lintegral_const_mul _ (hm X Y), volume_pi]
    refine lintegral_mono fun Z => ?_
    rw [← lintegral_mul_const _ hf,volume_pi]
    refine lintegral_mono fun Q => ?_
    exact (mul_le_mul' (t.zero_detach A Q X Z) (ih Q Z)).trans_eq (by ring)

theorem arm_detach {l : ℕ} (hl : 1 ≤ l) (A B : ι → Plane) (X Y : κ → Plane) :
    t.arm l (Sum.elim A X) (Sum.elim B Y) ≤ free (l*t.step) A B * t.arm l X Y := by
  have hv := t.detach (l-1) A B X Y
  rw [Nat.cast_sub hl,Nat.cast_one,sub_add_cancel] at hv
  exact hv

end Mesh
end BoseGas2D.Gas.Seam
