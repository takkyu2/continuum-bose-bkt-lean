module

public import Bulk.Critical

/-! # Ideal activity, its inverse, and finite obstructions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Filter Topology Finset
variable {q z x : ℝ}

def series (z : ℝ) := ∑' i : ℕ, vacuum (i+1) * z^(i+1)

lemma term_nn (hz : 0 ≤ z) (i : ℕ) : 0 ≤ vacuum (i+1) * z^(i+1) :=
  mul_nonneg (vacuum_pos (by omega)).le (by positivity)

lemma term_le (hz : 0 ≤ z) (h1 : z ≤ 1) (i : ℕ) :
    ‖vacuum (i+1) * z^(i+1)‖ ≤ vacuum (i+1) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (term_nn hz i)]
  exact mul_le_of_le_one_right (vacuum_pos (by omega)).le (pow_le_one₀ hz h1)

lemma summable (hz : 0 ≤ z) (h1 : z ≤ 1) :
    Summable (fun i : ℕ => vacuum (i+1) * z^(i+1)) :=
  .of_norm_bounded vac_summable (term_le hz h1)

lemma at_one : series 1 = critical := by simp [series,critical]

lemma at_zero : series 0 = 0 := by simp [series]

lemma strict (hq : 0 ≤ q) (h : q < z) (h1 : z ≤ 1) : series q < series z := by
  refine Summable.tsum_lt_tsum (i:=0) ?_ ?_ (summable hq (h.le.trans h1))
    (summable (hq.trans h.le) h1)
  · intro i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h.le _) (vacuum_pos (by omega)).le
  · simpa using mul_lt_mul_of_pos_left h (vacuum_pos (by decide : 1 ≤ 1))

lemma series_cont : ContinuousOn series (Set.Icc 0 1) :=
  continuousOn_tsum (f:=fun (i : ℕ) (z : ℝ) => vacuum (i+1) * z^(i+1))
    (fun _ => by fun_prop) vac_summable (fun i _ h => term_le h.1 h.2 i)

lemma solve (hx : 0 < x) : ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ series z = min x critical := by
  have hm := lt_min hx critical_pos
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc zero_le_one series_cont
    (show min x critical ∈ Set.Icc (series 0) (series 1) by
      rw [at_zero,at_one]; exact ⟨hm.le,min_le_right _ _⟩)
  exact ⟨z,lt_of_le_of_ne hz.1 (fun h => by rw [← h,at_zero] at he; exact hm.ne he),
    hz.2,he⟩

lemma obstacle (hz : 0 ≤ z) (h1 : z ≤ 1) (h : x < series z) :
    ∃ B : ℕ, x < ∑ i ∈ range B, vacuum (i+1) * z^(i+1) :=
  ((summable hz h1).hasSum.tendsto_sum_nat.eventually (lt_mem_nhds h)).exists

lemma supercritical_term (hx : 0 < x) (hz : 1 < z) :
    ∃ k : ℕ, 1 ≤ k ∧ x < vacuum k * z^k := by
  have hz' := zero_lt_one.trans hz
  have hc := Real.log_pos hz
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/2) _ hc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (x * (4 * Real.pi)^(3/2:ℝ))
  rw [mul_zero] at ht
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop (1:ℕ)).and (ht.eventually (gt_mem_nhds one_pos))).exists
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨k,hk,?_⟩
  dsimp only [Function.comp_apply] at h
  rw [neg_mul,Real.exp_neg,mul_comm (Real.log _),Real.exp_nat_mul, Real.exp_log hz'] at h
  rw [vacuum,Real.rpow_neg (by positivity),Real.mul_rpow (by positivity) hk'.le]
  field_simp at h ⊢
  linarith

lemma above_one (hx : 0 < x) (hz : 1 < z) :
    ∃ B : ℕ, x < ∑ i ∈ range B, vacuum (i+1) * z^(i+1) := by
  obtain ⟨k,hk,h⟩ := supercritical_term hx hz
  refine ⟨k, h.trans_le ?_⟩
  have hs := single_le_sum (s:=range k) (f:=fun i => vacuum (i+1) * z^(i+1))
    (fun i _ => term_nn (zero_lt_one.trans hz).le i) (mem_range.mpr (by omega : k-1 < k))
  rwa [Nat.sub_add_cancel hk] at hs

end Bulk.Fugacity
