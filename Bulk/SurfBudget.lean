module

public import Bulk.SurfFinite
public import Bulk.BathBound

/-! # Paying the source only for particles above the ideal threshold -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology Fugacity AddOne
variable {h q ξ η u w r₀ M y : ℝ} {P : ℕ → ℝ}

def excess (x y : ℝ) := max 0 (x-y)

lemma gain (hs : 0 < s) (he : 0 < η)
    (hk : ∀ j < n, P j / P (j+1) ≤ Real.exp η)
    (hl : ∀ j < n, ((j+1:ℕ):ℝ) ≤ y → P j / P (j+1) ≤ Real.exp (-s))
    (j : ℕ) (hj : j < n) :
    Real.exp s * (P j / P (j+1)) ≤
      Real.exp (η + s*(excess ((j+1:ℕ)+1:ℝ) y - excess ((j:ℝ)+1) y)) := by
  have he' : excess ((j:ℝ)+1) y ≤ excess ((j+1:ℕ)+1:ℝ) y := by
    unfold excess
    gcongr <;> simp
  rcases le_or_gt ((j+1:ℕ):ℝ) y with h|h
  · refine (mul_le_mul_of_nonneg_left (hl j hj h) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    exact Real.one_le_exp_iff.mpr (add_nonneg he.le (mul_nonneg hs.le (sub_nonneg.mpr he')))
  · refine (mul_le_mul_of_nonneg_left (hk j hj) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    push_cast at h ⊢
    unfold excess
    rw [max_eq_right (by linarith),max_eq_right (by linarith)]
    ring

lemma budget (hs : 0 < s) (he : 0 < η) (hp : ∀ j, 0 < P j)
    (hk : ∀ j < n, P j / P (j+1) ≤ Real.exp η)
    (hl : ∀ j < n, ((j+1:ℕ):ℝ) ≤ y → P j / P (j+1) ≤ Real.exp (-s))
    (hj : j ≤ n) :
    Real.exp (s*((n-j:ℕ):ℝ)) * P j / P n ≤
      Real.exp (η*((n-j:ℕ):ℝ)+s*(excess ((n:ℝ)+1) y - excess ((j:ℝ)+1) y)) := by
  induction n,hj using Nat.le_induction with
  | base => simp [(hp _).ne']
  | succ n h ih =>
    have hy := gain hs he hk hl n (Nat.lt_succ_self _)
    have hn := ih (fun j hj => hk j (by omega)) (fun j hj => hl j (by omega))
    refine le_trans ?_ ((mul_le_mul hn hy
      (mul_nonneg (Real.exp_pos _).le (div_pos (hp _) (hp _)).le) (Real.exp_pos _).le).trans ?_)
    · rw [Nat.succ_sub h,Nat.cast_succ,mul_add,mul_one,Real.exp_add]
      exact le_of_eq (by field_simp [(hp _).ne'])
    · rw [← Real.exp_add,Nat.succ_sub h,Nat.cast_succ]
      exact le_of_eq (by congr 1;push_cast;ring)

end Bulk.Surf
