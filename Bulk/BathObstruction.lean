module

public import Bulk.BathReturn
public import Bulk.FugacityUpper

/-! # A test using the full self-interaction sum for the ratio of consecutive partition functions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bath
open MeasureTheory Set Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open Finset Tag LoopBounds AddOne

lemma portion (hv : IsRepulsive v) (hL : 1 ≤ L) (hD : 0 < D)
    (hn : ((n+1:ℕ):ℝ) ≤ D * L^3) {B : ℕ} (hB : B ≤ n+1) :
    ∑ i ∈ range B, lower (atHeat L) D (strength v) (i+1) *
        (partZ v L (n-i) / partZ v L (n+1)) ≤ ((n+1:ℕ):ℝ) / L^3 := by
  have hl := one_pos.trans_le hL
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun i => len v L 1 n (i+1))
    (range_mono hB) (fun i _ _ => len_nn hv hl one_pos n (i+1))
  rw [total_len hv hl one_pos] at hs
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity) hs)
  rw [mul_sum]
  refine sum_le_sum fun i h => (Bath.returns hv hL hD hn ?_).1
  exact Nat.le_of_lt_succ (mem_range.mp ((range_mono hB) h))

lemma control (hv : IsRepulsive v) (hL : 1 ≤ L) (hD : 0 < D) {C : ℝ} (hc : 0 < C)
    (hn : ((n+1:ℕ):ℝ) ≤ D*L^3) (hs : slow (partZ v L) (C/L^3) (n+1))
    (hq : 0 < q) (hz : q < z)
    (hb : (B:ℝ) * (C / L^3) ≤ z - q)
    (hh : (B:ℝ) / L^3 ≤ z * lower (atHeat L) D (strength v) 1)
    (h : D < ∑ i ∈ range B, lower (atHeat L) D (strength v) (i+1) * q^(i+1)) :
    step (partZ v L) n ≤ z := by
  have hl := one_pos.trans_le hL
  have hp := partZ_pos hv hl
  by_cases hB : B ≤ n+1
  · by_contra! ht
    have hb' : q + B * (C / L^3) ≤ step (partZ v L) n := by linarith
    refine h.not_ge ((le_trans (sum_le_sum ?_) (portion hv hL hD hn hB)).trans
      ((div_le_iff₀ (by positivity)).mpr hn))
    intro i h'
    exact mul_le_mul_of_nonneg_left (backwards hp hq.le (by positivity) hs hB hb' (mem_range.mp h'))
      (lower_pos (atHeat L) D _ (Nat.succ_pos i)).le
  · have ht := portion hv hL hD hn (by omega : 1 ≤ n+1)
    simp only [sum_range_one,Nat.zero_add,Nat.sub_zero] at ht
    rw [← mul_le_mul_iff_right₀ (lower_pos (atHeat L) D (strength v) (by decide : 1 ≤ 1)),
        mul_comm _ z]
    exact ht.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : n+1 ≤ B))
      (by positivity)).trans hh)

end Bulk.Bath
