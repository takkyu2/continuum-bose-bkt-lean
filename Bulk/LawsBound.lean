module

public import Bulk.GemRiemann
public import Bulk.LawsRecursion

/-! # Quantitative convergence of uniform permutation lengths to Poisson–Dirichlet(1) -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

def scale (m : ℕ) : ℝ := 2*(1/2:ℝ)^m

lemma scale_pos (m : ℕ) : 0 < scale m := by unfold scale;positivity

lemma scale_next (m : ℕ) : scale (m+1) = scale m/2 := by unfold scale;rw [pow_succ];ring

lemma error_sum (hn : 0 < n) (hc : 0 ≤ c) (m : ℕ) :
    (∑ j ∈ range n, c/n*(j*scale m + m)) + c ≤ c * (n*scale (m+1) + (m+1:ℕ)) := by
  rw [← mul_sum,sum_add_distrib,← sum_mul,arithmetic,sum_const,card_range,
    nsmul_eq_mul,scale_next,Nat.cast_add,Nat.cast_one]
  have hp : 0 < (n:ℝ) := by positivity
  field_simp
  nlinarith [mul_nonneg hc ((scale_pos m).le),mul_nonneg (mul_nonneg hp.le hc) (scale_pos m).le]

def Quality (m : ℕ) := ∀ (n : ℕ) {c : ℝ} {F : (ℕ → ℝ) → ℝ}, Test F c →
    (n:ℝ) * |uniform n F - pdOne F| ≤ c * (n*scale m + m)

lemma step_bound (h : Quality m) (hF : Test F c) (hn : 0 < n) (hj : j < n) :
    |step n F j - pdOne (shrink F (1-(j:ℝ)/n))| ≤ c/n*(j*scale m + m) := by
  have ha : 1-(j:ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hj.le)),
      sub_le_self _ (by positivity)⟩
  have ht := hF.shrink ha
  rw [sub_sub_cancel] at ht
  unfold step
  rcases Nat.eq_zero_or_pos j with hj'|hj'
  · subst j
    refine (ht.vs_uniform 0).trans ?_
    simp only [Nat.cast_zero,zero_div,mul_zero,zero_mul,zero_add]
    exact mul_nonneg (div_nonneg hF.rate (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < j)
  exact (h j ht).trans_eq (by ring)

lemma quality (m : ℕ) : Quality m := by
  induction m with
  | zero =>
    intro n c F hF
    exact (mul_le_mul_of_nonneg_left (hF.vs_uniform n) (Nat.cast_nonneg _)).trans_eq
      (by simp [scale];ring)
  | succ m ih =>
    intro n c F hF
    rcases Nat.eq_zero_or_pos n with hn|hn
    · subst n
      simp only [Nat.cast_zero,zero_mul,zero_add]
      exact mul_nonneg hF.rate (Nat.cast_nonneg _)
    let g (j : ℕ) := pdOne (shrink F (1-(j:ℝ)/n))
    have h₀ : |(∑ j ∈ range n, step n F j) - (∑ j ∈ range n, g j)| ≤
        ∑ j ∈ range n, c/n*(j*scale m + m) := by
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj =>
        step_bound ih hF hn (mem_range.mp hj))
    conv_lhs => lhs;rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
    rw [← abs_mul,mul_sub,recurrence hn]
    exact (abs_sub_le _ (∑ j ∈ range n, g j) _).trans
      ((add_le_add h₀ (hF.discrete hn)).trans (error_sum hn hF.rate m))

theorem uniform_limit (hF : Test F 1) (hn : 0 < n) (m : ℕ) :
    |uniform n F - pdOne F| ≤ 2*(1/2:ℝ)^m + m/n := by
  have hp : (0:ℝ) < n := by positivity
  apply le_of_mul_le_mul_left _ hp
  refine (quality m n hF).trans_eq ?_
  rw [one_mul,mul_add,mul_div_cancel₀ _ hp.ne'];rfl

end Bulk.PD
