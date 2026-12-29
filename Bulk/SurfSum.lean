module

public import Bulk.SurfBudget
public import Bulk.SurfCaps

/-! # Exponential cost of the entire canonical sum -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology Fugacity AddOne
variable {h q ξ η u w r₀ M y : ℝ} {P : ℕ → ℝ}

lemma term (hs : 0 < s) (he : 0 < ε) (hp : ∀ j, 0 < P j)
    (hk : ∀ j < n, P j / P (j+1) ≤ Real.exp (s*ε))
    (hl : ∀ j < n, ((j+1:ℕ):ℝ) ≤ y → P j / P (j+1) ≤ Real.exp (-s))
    (hi : i ≤ n) :
    Real.exp (s*i) * P (n-i) ≤
      Real.exp (s*ε*n+s*excess ((n:ℝ)+1) y) * P n := by
  have h := budget hs (mul_pos hs he) hp hk hl (Nat.sub_le n i)
  rw [Nat.sub_sub_self hi] at h
  refine (div_le_iff₀ (hp _)).mp (h.trans ?_)
  apply Real.exp_le_exp.mpr
  have ha := show 0 ≤ excess ((↑(n-i:ℕ):ℝ)+1) y from le_max_left _ _
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by positivity))
    (mul_le_mul_of_nonneg_left (sub_le_self _ ha) hs.le)

lemma n_slope (he : 0 < ε) (h1 : ε ≤ 1) (hN : 0 < x)
    (hn : 1 ≤ ε*x) (hV : 0 ≤ y) :
    excess (x+1) ((1-ε)*y) ≤ (max 0 (1-y/x) + 2*ε)*x := by
  have ha : 0 ≤ max 0 (1-y/x) := le_max_left _ _
  have hb := mul_le_mul_of_nonneg_right (le_max_right 0 (1-y/x)) hN.le
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hN.ne'] at hb
  refine max_le (by positivity) ?_
  rcases le_total y x with h|h
  · linarith [mul_le_mul_of_nonneg_left h he.le]
  · linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1),mul_nonneg ha hN.le]

lemma sum_bound (hs : 0 < s) (he : 0 < ε) (h1 : ε ≤ 1) (hp : ∀ j, 0 < P j)
    (hk : ∀ j < n, P j / P (j+1) ≤ Real.exp (s*ε))
    (hl : ∀ j < n, ((j+1:ℕ):ℝ) ≤ (1-ε)*y → P j / P (j+1) ≤ Real.exp (-s))
    (hV : 0 ≤ y) (hn : 1 ≤ ε*n) (hu : (n:ℝ)+1 ≤ Real.exp (s*ε*n)) :
    (∑ i ∈ range (n+1), Real.exp (s*i) * P (n-i)) ≤
      Real.exp (s*((max 0 (1-y/n)+4*ε)*n)) * P n := by
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_right (one_pos.trans_le hn) he.le
  have hb := n_slope he h1 hn' hn hV
  refine (sum_le_sum (fun i hi => term hs he hp hk hl (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hp n).le
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hb hs.le])

end Bulk.Surf
