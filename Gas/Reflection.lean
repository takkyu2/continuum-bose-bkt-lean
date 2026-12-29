module

public import BoseGas2D.Gas.WaitLowerKer
public import BoseGas2D.Gas.RareArmsConf

/-! # Reflection about the middle of a time interval -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Gauge
open Chessboard RareArms
open WaitLower (kp)

section Algebra
variable {K : Type*} [Semigroup K]

lemma full (p : ℕ) : 2^(p+1)-1 = (2^p-1)+(2^p-1)+1 := by
  have := Nat.one_le_two_pow (n := p)
  rw [pow_succ]
  omega

lemma power (A : K) (p : ℕ) : dyadicPow p A = kp A (2^p-1) := by
  rw [← dyadicProd_const,dyadicProd_eq_rightProd]
  rfl

lemma square (A : K) (p : ℕ) :
    dyadicPow (p+1) A = dyadicPow p A * dyadicPow p A := by
  rw [power, full, WaitLower.kp_add, power]

variable [StarMul K]

lemma star_power (A : K) (p : ℕ) : star (dyadicPow p A) = dyadicPow p (star A) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [square,star_mul,ih,← square]

lemma reflection (tr : K → ℝ≥0∞) (hcomm : ∀ a b, tr (a*b) = tr (b*a))
    (hcs : ∀ a b, tr (a*b) ^ 2 ≤ tr (star a * a) * tr (star b * b))
    (A : K) (p : ℕ) :
    tr (dyadicPow p A * star (dyadicPow p A)) ≤ tr (dyadicPow p (A * star A)) := by
  let F (i : ℕ) := if i < 2^p then A else star A
  have h := trace_dyadicProd_pow_le tr hcomm hcs p F
  have ha : dyadicProd (p+1) F = dyadicPow p A * star (dyadicPow p A) := by
    rw [dyadicProd_eq_rightProd,full,WaitLower.rightProd_add,star_power,power,power]
    have := Nat.one_le_two_pow (n := p)
    congr 1
    · exact WaitLower.rightProd_congr fun i hi => if_pos (by omega)
    · exact WaitLower.rightProd_congr fun i hi => if_neg (by omega)
  have hb (i : ℕ) : tr (dyadicPow p (star (F i) * F i)) = tr (dyadicPow p (A * star A)) := by
    unfold F
    split_ifs
    · exact trace_dyadicPow_mul_comm tr hcomm p (star A) A
    rw [star_star]
  simp only [ha,hb,Finset.prod_const,Finset.card_range] at h
  exact Chessboard.le_of_pow_le_pow (by positivity) h

end Algebra

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {n : ℕ}

theorem reflect (A : ConfKer ν n) (p : ℕ) :
    symTr (dyadicPow p A * star (dyadicPow p A)) ≤ symTr (dyadicPow p (A * star A)) :=
  reflection (K := ConfKer ν n) (symTr (ν := ν) (n := n)) (symTr_comm (ν := ν) (n := n)) (symTr_sq_le (ν := ν) (n := n)) A p

lemma avg_left (A : ConfKer ν n) (π : Equiv.Perm (Fin n)) (X Z : Fin n → Y) :
    avg A (X ∘ π) Z = avg A X Z := by
  have h := avg_relabel (star A) π Z X
  simpa only [avg_star] using h

lemma avg_apply (A B : ConfKer ν n) (X Z : Fin n → Y) :
    avg (A*B) X Z = ∫⁻ U, A.val X U * avg B U Z ∂confM ν n := by
  have hm (π : Equiv.Perm (Fin n)) : Measurable fun U : Fin n → Y =>
      A.val X U * B.val U (Z ∘ π) :=
    (A.measurable_comp measurable_const measurable_id).mul
      (B.measurable_comp measurable_id measurable_const)
  rw [avg]
  simp_rw [mul_val]
  rw [← lintegral_finsetSum _ fun π _ => hm π,
    ← lintegral_const_mul _ (Finset.measurable_fun_sum _ fun π _ => hm π)]
  refine lintegral_congr fun U => ?_
  rw [← Finset.mul_sum,avg,mul_left_comm]

lemma avg_mul (A B : ConfKer ν n) (X Z : Fin n → Y) :
    avg (A*B) X Z = ∫⁻ U, avg A X U * avg B U Z ∂confM ν n := by
  rw [avg_apply]
  have hh (π : Equiv.Perm (Fin n)) :
      ∫⁻ U, A.val X (U ∘ π) * avg B U Z ∂confM ν n =
        ∫⁻ U, A.val X U * avg B U Z ∂confM ν n := by
    symm
    rw [← lintegral_relabel π (fun U => A.val X U * avg B U Z)]
    simp_rw [avg_left]
  have hm (π : Equiv.Perm (Fin n)) : Measurable fun U : Fin n → Y =>
      A.val X (U ∘ π) * avg B U Z :=
    (A.measurable_comp measurable_const (measurable_relabel π measurable_id)).mul
      (measurable_avg B measurable_id measurable_const)
  rw [← sum_perm_const n (∫⁻ U, A.val X U * avg B U Z ∂confM ν n),
    Finset.sum_congr rfl fun π _ => (hh π).symm,
    ← lintegral_finsetSum _ fun π _ => hm π,
    ← lintegral_const_mul _ (Finset.measurable_fun_sum _ fun π _ => hm π)]
  refine lintegral_congr fun U => ?_
  rw [← Finset.sum_mul,← mul_assoc]
  rfl

end BoseGas2D.Gas.Gauge
