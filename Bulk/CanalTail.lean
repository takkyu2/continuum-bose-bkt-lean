module

public import Bulk.CanalWide

/-! # Uniform in the mesh, the tail is bounded by a broadened free kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Canal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

def rate (D : ℝ) := Real.exp (-(144⁻¹ * D ^ 2 - 4))

lemma rate_pos (D : ℝ) : 0 < rate D := Real.exp_pos _

lemma tail (hL : 0 < L) (hh : 0 < h) {D : ℝ} (hD : 0 ≤ D)
    (y z : Space) (j : ℕ) :
    bridge (j:=j) L h y z (out L (D*√((j+1:ℕ)*h)) z) ≤
      ENNReal.ofReal (rate D) * hop L (2*((j+1:ℕ)*h)) y z := by
  haveI : Fact (0 < h) := ⟨hh⟩
  let R := D * √((j+1:ℕ)*h)
  have hm : Measurable (out (j:=j) L R z) := out_meas measurable_const measurable_id _ _
  rw [lift hL hh hm (fixed _ _ _ _),hop,pheat,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  have he (w : Leg j) : out L R z w = out L R (z+period L u) w := by
    simpa [period_zero] using (wide_per L R z w 0 u).symm
  have hbound := FreePaths.armIntegral_isLong_le (h:=h) (j:=j) hD y (z + period L u)
  have heq : (j:ℝ)+1 = (j+1:ℕ) := by simp
  rw [heq] at hbound
  refine le_trans ?_ (hbound.trans_eq ?_)
  · exact lintegral_mono fun w => mul_le_mul_right ((he w).le.trans (wide_le _ _ _ _)) _
  rw [add_sub_right_comm,ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

lemma small {u : ℝ} (hu : 0 < u) : ∃ D : ℝ, 1 ≤ D ∧ rate D ≤ u := by
  obtain ⟨D,hD,hD'⟩ : ∃ D : ℝ, 1 ≤ D ∧ 144*(4-Real.log u) ≤ D^2 := by
    refine ⟨max 1 (√(144*(4-Real.log u))),le_max_left _ _,?_⟩
    rcases le_total (144*(4-Real.log u)) 0 with h|h
    · exact h.trans (sq_nonneg _)
    exact (Real.sq_sqrt h).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _)
  refine ⟨D,hD,?_⟩
  exact (Real.exp_le_exp.mpr (by linarith : -(144⁻¹*D^2-4) ≤ Real.log u)).trans_eq (Real.exp_log hu)

end Bulk.Canal
