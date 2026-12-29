module

public import Gas.TubeCover
import all BoseGas2D.Gas.LimitLower

/-! # A uniform probability bound for any pair of covering routes -/

public section
noncomputable section
open MeasureTheory Equiv Set Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Tube
open Disk LoopChain Bath Limit

variable {k n : ℕ} {ρ L T B : ℝ} {p q : W} {H : W → ℝ≥0∞}

lemma grid_nonneg (ρ L : ℝ) (hT : 0 < T) (j : ℕ) {F : Record.Obs n} (hf : Record.UnitBound F) :
    0 ≤ Record.score L (Tag.grid ρ L T j n) F := by
  have hK := isDominated_gridKernel (ι := Fin n) (measurable_disk ρ) L (one_div_pos.mpr hT) 1 j
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun π _ => tsum_nonneg fun u => mul_nonneg (hf π u).1 (shiftTrace_nonneg hK u))

lemma covered_score (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T)
    (hn : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2) (f : ℕ → ℝ≥0∞) {F : Record.Obs (n+1)}
    (hf : Record.UnitBound F)
    (he : ∀ π u, ENNReal.ofReal (F π u) = f (orbit π 0).card * H (∑ i, u i))
    (hk : k ≤ n) (hfk : f (k+1) = 1)
    (hp : Arrives L (1/T) B k p) (hq : Arrives L (1/T) B k q) (hc : ∀ v, 1 ≤ H (p+v) + H (q+v)) :
    (L^2 * unitMass (1/T) B ^ (k+1)) *
      (Real.exp (-(((k+1:ℕ):ℝ) * (2*Real.pi/T))) * Tag.partition ρ L T (n-k)) ≤
      2 * (((n+1:ℕ) : ℝ) * Record.score L (planeKernel (disk ρ) L (1/T)) F) := by
  have hL0 := one_pos.trans_le hL
  have hρ0 := one_pos.trans_le hρ
  have hb := unitMass_pos (one_div_pos.mpr hT) B
  refine le_of_tendsto_of_tendsto'
    (((Tag.grid_part_limit hρ hL0 hT (n-k)).const_mul _).const_mul _)
    (((Record.tendsto_score hρ hL0 hT hf).const_mul _).const_mul _) fun j => ?_
  have h₁ : gridPart (disk ρ) L T 1 j (n-k) =
      ENNReal.ofReal (Tag.mass L (Tag.grid ρ L T j (n-k)) (fun _ => 1)) := by
    rw [LimitLower.gridPart_eq (measurable_disk ρ) hL0 hT,Tag.mass_one]; rfl
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (grid_nonneg ρ L hT j hf)))).mp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le,← h₁,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
  exact covered_grid hρ0 hL hT hn j f hf he hk hfk hp hq hc

theorem covered_prob (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T)
    (hge : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ)) (hn : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2)
    (f : ℕ → ℝ≥0∞) {F : Record.Obs (n+1)} (hf : Record.UnitBound F)
    (he : ∀ π u, ENNReal.ofReal (F π u) = f (orbit π 0).card * H (∑ i, u i))
    (hk : k ≤ n) (hfk : f (k+1) = 1)
    (hp : Arrives L (1/T) B k p) (hq : Arrives L (1/T) B k q) (hc : ∀ v, 1 ≤ H (p+v) + H (q+v)) :
    (unitMass (1/T) B * step ρ T)^(k+1) / (4*ρ) ≤ boseMean ρ L T (n+1) F := by
  have hL0 := one_pos.trans_le hL
  have hρ0 := one_pos.trans_le hρ
  have hz := partition_pos hρ hL0 hT (n+1)
  let S := Record.score L (planeKernel (disk ρ) L (1/T)) F
  have hs : 0 ≤ S := ge_of_tendsto' (Record.tendsto_score hρ hL0 hT hf)
    (fun j => grid_nonneg ρ L hT j hf)
  have hr := step_ratio hρ hL hT hge (Nat.succ_le_succ hk)
  rw [Nat.add_sub_add_right] at hr
  have hu := unitMass_pos (one_div_pos.mpr hT) B
  have hm := (mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ L^2 * unitMass (1/T) B^(k+1))).trans
    (covered_score hρ hL hT hn f hf he hk hfk hp hq hc)
  have h' := hm.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hn hs) (by norm_num : (0:ℝ) ≤ 2))
  rw [Record.score_mean, div_le_div_iff₀ (by positivity) hz,mul_pow]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL0)
  unfold Tag.partition at h'
  rw [Nat.succ_eq_add_one] at h'
  convert h' using 1 <;> ring

end BoseGas2D.Gas.Tube
