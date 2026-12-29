module

public import Mathlib

/-! # Parameters of the exponential count estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Empirical

open Filter Topology
variable {V x y d ε η r : ℝ} {N k : ℕ}

lemma ratio_choice (hη : 0 < η) (hy : η < y) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ y-2*η ≤ (y-η)*r ∧ y+η ≤ (y+2*η)*r := by
  have hp := hη.trans hy
  refine ⟨(y+η)/(y+2*η),by positivity,(div_lt_one (by positivity)).mpr (by linarith),?_,?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg η]
  · rw [mul_div_cancel₀ _ (by positivity : y+2*η ≠ 0)]

lemma budget (hη : 0 < η) (hx : 0 < x) (hd : 0 < d) (hk : 0 < k)
    (hr : 0 < r) (hr' : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ V : ℝ in atTop, ∃ m : ℕ,
      (m:ℝ)*k ≤ η*V ∧ (m:ℝ)*k ≤ d*V ∧ (m:ℝ)*k < x/2*V ∧
      r^m ≤ Real.exp (-c*V) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let a := min (min η d) (x/4) / k
  have ha : 0 < a := by unfold a; positivity
  have hu : a*k = min (min η d) (x/4) := div_mul_cancel₀ _ hk'.ne'
  have hn := Real.log_neg hr hr'
  refine ⟨-Real.log r * a / 2, div_pos (mul_pos (neg_pos.mpr hn) ha) two_pos,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop 2)] with V hV h₀
  let m := ⌊a*V⌋₊
  have hl : a*V/2 ≤ (m:ℝ) := by
    change 2 ≤ a*V at h₀
    unfold m
    linarith [Nat.lt_floor_add_one (a*V)]
  have ht : (m:ℝ)*k ≤ min (min η d) (x/4)*V := by
    rw [← hu,mul_right_comm a]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hk'.le
  have hs := le_min_iff.mp (show a*k ≤ min (min η d) (x/4) from hu.le)
  rw [← hu] at ht
  refine ⟨m,ht.trans (mul_le_mul_of_nonneg_right (le_min_iff.mp hs.1).1 hV.le),
    ht.trans (mul_le_mul_of_nonneg_right (le_min_iff.mp hs.1).2 hV.le),
    ht.trans_lt (mul_lt_mul_of_pos_right (hs.2.trans_lt (by linarith)) hV),?_⟩
  conv_lhs => rw [← Real.exp_log hr,← Real.exp_nat_mul]
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonpos_right hl hn.le]

lemma convert_tail (hx : 0 < x) (hV : 0 < V) (hε : 0 < ε) (hN : x/2*V ≤ (N:ℝ))
    (hη : 3*η ≤ ε*x/4)
    (hd : |(N:ℝ)/V*(y/x)-y| ≤ ε*x/4) {t : ℝ}
    (h : ε ≤ |t / N - y/x|) :
    t ≤ (y-3*η)*V ∨ (y+3*η)*V ≤ t := by
  have hn := lt_of_lt_of_le (by positivity) hN
  have hh : |(N:ℝ)*(y/x)-y*V| ≤ ε*x/4*V := by
    have hg := mul_le_mul_of_nonneg_right hd hV.le
    rw [← abs_of_pos hV,← abs_mul,abs_of_pos hV] at hg
    convert hg using 2
    field_simp
  rw [le_abs] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  rcases h with h | h
  · have ht := (le_div_iff₀ hn).mp (le_sub_iff_add_le.mp h)
    right
    linarith [mul_le_mul_of_nonneg_right hη hV.le,mul_le_mul_of_nonneg_left hN hε.le]
  · rw [neg_sub] at h
    have ht := (div_le_iff₀ hn).mp (le_sub_comm.mp h)
    left
    linarith [mul_le_mul_of_nonneg_right hη hV.le,mul_le_mul_of_nonneg_left hN hε.le]

end Bulk.Empirical
