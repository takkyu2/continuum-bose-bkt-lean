module

public import Bulk.FugacityHeat
public import Bulk.FugacitySeries

/-! # Passage to the ideal series with a geometric weight -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Filter Topology Finset Tag
variable {q L c : ℝ}

def live (L q : ℝ) (i : ℕ) := torus L (i+1) * q^(i+1)

lemma live_nn (hq : 0 ≤ q) (i : ℕ) : 0 ≤ live L q i :=
  mul_nonneg (torus_nn _ _) (by positivity)

lemma live_le (hL : 1 ≤ L) (hq : 0 ≤ q) (i : ℕ) :
    ‖live L q i‖ ≤ prefactor 1 * q^(i+1) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (live_nn hq i)]
  exact mul_le_mul_of_nonneg_right (torus_cap hL (Nat.succ_pos _)) (by positivity)

lemma majorant (hq : 0 ≤ q) (h1 : q < 1) :
    Summable (fun i : ℕ => prefactor 1 * q^(i+1)) :=
  ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq h1)).mul_left _

lemma live_sum (hL : 1 ≤ L) (hq : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    ∑ i ∈ range n, live L q i ≤ ∑' i, live L q i :=
  Summable.sum_le_tsum _ (fun i _ => live_nn hq i)
    (Summable.of_norm_bounded (majorant hq h1) (live_le hL hq))

lemma live_lim (hq : 0 ≤ q) (h1 : q < 1) :
    Tendsto (fun L : ℝ => ∑' i, live L q i) atTop (𝓝 (series q)) :=
  tendsto_tsum_of_dominated_convergence (majorant hq h1)
    (fun i => (torus_lim (Nat.succ_pos i)).mul_const _) ((eventually_ge_atTop 1).mono
      fun _ hL => live_le hL hq)

lemma tail_lim (hq : 0 ≤ q) (h1 : q < 1) (hc : 0 < c) (D : ℝ) :
    Tendsto (fun L : ℝ => (∑' i, live L q i) + D * L^3 *
        (prefactor 1 * Real.exp (-c * L^3))) atTop (𝓝 (series q)) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hc).comp
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0))).const_mul (D*prefactor 1)
  rw [mul_zero] at ht
  have he := (live_lim hq h1).add ht
  rw [add_zero] at he
  refine he.congr' (Eventually.of_forall fun L => ?_)
  simp only [Real.rpow_one,Function.comp_apply]
  ring

end Bulk.Fugacity
