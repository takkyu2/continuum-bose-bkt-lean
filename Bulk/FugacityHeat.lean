module

public import Bulk.FugacityGrid

/-! # The heat of a finite return in expanding periodic boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Filter Topology Tag LoopBounds
open scoped ENNReal
variable {k : ℕ} {L : ℝ}

lemma torus_nn (L : ℝ) (k : ℕ) : 0 ≤ torus L k := ENNReal.toReal_nonneg

lemma torus_cap (hL : 1 ≤ L) (hk : 1 ≤ k) : torus L k ≤ prefactor 1 := by
  have h := heat_bound (by simpa using hL : max 1 (Real.sqrt (1/1)) ≤ L) one_pos
    (show 1/1 ≤ (k:ℝ) by simpa using hk)
  exact ENNReal.toReal_le_of_le_ofReal (prefactor_pos one_pos).le h

open Unfold

lemma heat_lim (hk : 1 ≤ k) (u : Fin 3 → ℤ) :
    Tendsto (fun L : ℝ => heat k (0 + period L u)) atTop
      (𝓝 (if u = 0 then vacuum k else 0)) := by
  by_cases hu : u = 0
  · simp [hu,period_zero,heat,vacuum]
  have hu' : period 1 u ≠ 0 := by
    intro h
    apply hu
    ext i
    simpa [period] using congrArg (fun z : Space => z i) h
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn := norm_pos_iff.mpr hu'
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (((tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ))).atTop_mul_const
      (pow_pos hn 2)).atTop_div_const (show 0 < 4*(k:ℝ) by positivity))
  have hp (L : ℝ) : period L u = L • period 1 u := by ext; simp [period]
  rw [if_neg hu]
  have h := ht.const_mul (vacuum k)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun L => ?_)
  dsimp only [Function.comp_apply]
  rw [zero_add,hp L,heat,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_div]
  rfl

lemma torus_lim (hk : 1 ≤ k) : Tendsto (fun L : ℝ => torus L k) atTop (𝓝 (vacuum k)) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hs := summable_heat one_pos hk' 0
  have ht := tendsto_tsum_of_dominated_convergence hs (heat_lim hk) (by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL u
    have hl := one_pos.trans_le hL
    have hp : period L u = L • period 1 u := by ext; simp [period]
    rw [Real.norm_eq_abs, abs_of_nonneg (heat_nonneg hk' _)]
    simp only [heat,hp,zero_add,norm_smul,Real.norm_eq_abs, abs_of_pos hl]
    have h : ‖period 1 u‖ ≤ L * ‖period 1 u‖ := le_mul_of_one_le_left (norm_nonneg _) hL
    gcongr)
  rw [tsum_eq_single 0 (fun u hu => if_neg hu), if_pos rfl] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  rw [torus,pheat,← ofReal_periodicHeat hl hk',ENNReal.toReal_ofReal (periodicHeat_nonneg hk' _ _)]
  rfl

end Bulk.Fugacity
