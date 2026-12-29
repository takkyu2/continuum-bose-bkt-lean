module

public import Gas.TubeRing
public import Gas.Observation

/-! # Keeping a condition on the total winding when extracting one actual cycle -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Tube
open Disk LoopChain Bath

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {j k n : ℕ} {ρ L h t B : ℝ}

def total (L h : ℝ) (H : W → ℝ≥0∞) (π : Perm ι) (v : ι → Leg j) :=
  ∑' r : ι → W, (∏ i, liftKernel L h (r i) (v i) (v (π i))) * H (∑ i, r i)

theorem total_meas (L h : ℝ) (H : W → ℝ≥0∞) (π : Perm ι) :
    Measurable (total (j := j) L h H π) := by
  unfold total
  exact Measurable.tsum fun r => (Finset.measurable_fun_prod _ fun i _ =>
    Unfold.measurable_liftKernel L h (r i) (measurable_pi_apply i)
      (measurable_pi_apply (π i))).mul_const _

theorem total_map (L h : ℝ) (H : W → ℝ≥0∞) (π : Perm ι) (v : ι → Leg j) (e : ι ≃ κ) :
    total L h H (e.permCongr π) (fun i => v (e.symm i)) = total L h H π v := by
  unfold total
  rw [← (Equiv.arrowCongr e (Equiv.refl W)).tsum_eq]
  refine tsum_congr fun r => ?_
  rw [← e.prod_comp,← e.sum_comp]
  simp only [permCongr_apply_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
    Function.comp_apply, Equiv.refl_apply]

def sector (ρ L h : ℝ) (j : ℕ) (H : W → ℝ≥0∞) [DecidableEq ι] (π : Perm ι) :=
  ∫⁻ v, total L h H π v * boltz (E ρ L h 1) v ∂Measure.pi fun _ => planeLegs L j

theorem map_sector [DecidableEq ι] [DecidableEq κ] (ρ L h : ℝ) (j : ℕ)
    (H : W → ℝ≥0∞) (e : ι ≃ κ) (π : Perm ι) :
    sector ρ L h j H (e.permCongr π) = sector ρ L h j H π := by
  unfold sector
  rw [lintegral_relabel (fun _ => planeLegs L j) e]
  refine lintegral_congr fun v => ?_
  rw [total_map, boltz_relabel]

def hit (q : W) (v : W) : ℝ≥0∞ := if v = q then 1 else 0

theorem flow_split (L h : ℝ) (H : W → ℝ≥0∞) (q : W) (π : Perm (Fin k))
    (σ : Perm (Fin n)) (u : Paths j k) (v : Paths j n) :
    flows L h π (hit q) u * flows L h σ (fun r => H (q + r)) v ≤
      total L h H (sumCongr π σ) (Sum.elim u v) := by
  unfold flows total
  rw [← ENNReal.tsum_mul_right,
    ← (Equiv.sumArrowEquivProdArrow (Fin k) (Fin n) W).symm.tsum_eq, ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun s => ?_
  rw [Fintype.prod_sum_type,Fintype.sum_sum_type]
  by_cases hq : ∑ i, r i = q
  · subst q
    simp only [hit,↓reduceIte,mul_one]
    rw [← mul_assoc]
    exact le_rfl
  · rw [hit,if_neg hq,mul_zero,zero_mul]
    exact bot_le

theorem insert_sector (hρ : 0 < ρ) (hL : 1 ≤ L) (hh : 0 < h) (ht : 0 < t)
    (he : ((j:ℝ)+1)*h = t) (hn : (n:ℝ) ≤ 2*ρ*L^2)
    (σ : Perm (Fin n)) (q : W) (H : W → ℝ≥0∞)
    (hp : ∀ x, ∃ C : Fin (k+1) → Plane, Route L t B x (x+period L q) C) :
    ENNReal.ofReal (L^2 * unitMass t B ^ (k+1)) *
      (entry j (k+1) h * old ρ L h 1 j σ (fun r => H (q+r))) ≤
      sector ρ L h j H (sumCongr (finRotate (k+1)) σ) := by
  let π := sumCongr (finRotate (k+1)) σ
  have hm : Measurable fun v : Fin (k+1) ⊕ Fin n → Leg j =>
      total L h H π v * boltz (E ρ L h 1) v :=
    (total_meas L h H π).mul (measurable_boltz (measurable_legEnergy (measurable_disk ρ) L h 1 j))
  have hr := ring_weight ρ hL hh ht he q (H := hit q) (by simp [hit]) hp
  refine (mul_le_mul_left hr _).trans ?_
  refine (factor hρ (one_pos.trans_le hL) hh hn 1 σ (fun r => H (q+r))
    (Measure.pi fun _ => planeLegs L j) (flows_meas L h (finRotate (k+1)) (hit q))).trans ?_
  rw [sector,disintegrate (fun _ => planeLegs L j) hm]
  exact lintegral_mono fun u => lintegral_mono fun v =>
    mul_le_mul_left (flow_split L h H q _ σ u v) _

end BoseGas2D.Gas.Tube
