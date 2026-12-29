module

public import Bulk.FugacityReturn
public import Bulk.RatioChemical

/-! # A common one-sided modulus for the thermal family -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open MeasureTheory Finset Filter Topology Tag LoopBounds AddOne
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T D R I q x z : ℝ} {n m j k i : ℕ}

def cap (D : ℝ) :=
  (1+prefactor 1*((4*Real.pi)^(3/2:ℝ)*D*Real.exp D)) /
    ((4*Real.pi)^(-(3/2:ℝ))*Real.exp (-D))

lemma cap_pos (hD : 0 < D) : 0 < cap D := by
  have hp := prefactor_pos one_pos
  unfold cap
  positivity

lemma common (hD : 0 < D) (hi : strength v ≤ 1) : increment v D 1 ≤ cap D := by
  have hp := prefactor_pos one_pos
  have hn := strength_nn v
  simp only [increment,cap,charge,rate,insertionCost,div_one,one_mul,mul_one]
  have h : D * strength v ≤ D := mul_le_of_le_one_right hD.le hi
  gcongr
  exact mul_le_of_le_one_right hp.le hi

lemma regular (hv : IsRepulsive v) (hL : 1 ≤ L) (hD : 0 < D) (hi : strength v ≤ 1)
    (hn : (n:ℝ) ≤ D * L^3) : slow (partZ v L) (cap D / L^3) n := by
  intro k hk
  have h := small hv hD one_pos (by simpa using hL : max 1 (Real.sqrt (1/1)) ≤ L) hn k hk
  have hl := one_pos.trans_le hL
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (common hD hi) (by positivity)))

lemma obstruction (hv : IsRepulsive v) (hL : 1 ≤ L) (hD : 0 < D)
    (hn : ((n+1:ℕ):ℝ) ≤ D * L^3) {B : ℕ} (hB : B ≤ n+1) :
    ∑ i ∈ range B, corrected D (strength v) (i+1) *
        (partZ v L (n-i) / partZ v L (n+1)) ≤ ((n+1:ℕ):ℝ) / L^3 := by
  have hl := one_pos.trans_le hL
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun i => len v L 1 n (i+1))
    (range_mono hB) (fun i _ _ => len_nn hv hl one_pos n (i+1))
  rw [total_len hv hl one_pos] at hs
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity) hs)
  rw [mul_sum]
  refine sum_le_sum fun i h => (returns hv hL hD hn ?_).1
  exact Nat.le_of_lt_succ (mem_range.mp ((range_mono hB) h))

lemma recursion (hv : IsRepulsive v) (hL : 1 ≤ L) (hD : 0 < D)
    (hn : ((n+1:ℕ):ℝ) ≤ D * L^3) :
    ((n+1:ℕ):ℝ) / L^3 ≤ ∑ i ∈ range (n+1), torus L (i+1) *
        (partZ v L (n-i) / partZ v L (n+1)) := by
  have hl := one_pos.trans_le hL
  have hs := congrArg (fun y => ((n+1:ℕ):ℝ) / L^3 * y) (total_len hv hl one_pos n)
  rw [mul_one,mul_sum] at hs
  refine hs.ge.trans (sum_le_sum fun i h => (returns hv hL hD hn ?_).2)
  exact Nat.le_of_lt_succ (mem_range.mp h)

end Bulk.Fugacity
