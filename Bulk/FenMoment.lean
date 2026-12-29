module

public import Bulk.FenExcess

/-! # An unrestricted moment for the number of omitted labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fen
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

lemma moment_eq' (v : Space → ℝ≥0∞) (L T a : ℝ) (Y : Score) (n : ℕ) :
    moment v L T a Y n = mass v L (1/T) (fun P => fac (a*Y n P)) := by
  unfold Reed.moment
  refine congrArg (mass v L (1/T) (n:=n)) (funext fun P => ?_)
  rw [Reed.shift,mul_zero,zero_add]

lemma add_moment (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : Separated L R O) (hR : 0 < R) (ha : 0 ≤ a)
    (hz : ∀ S : Finset (Fin m), laplace v L T (2*a) (Cane.field L R (selectB O S)) n ≤
      fac (2*a*(S.card*K))*Surf.Z v L T n)
    (hd : moment v L T a (damage L R b (2*K) O) n ≤ fac (m*x)*Surf.Z v L T n) :
    moment v L T (a/2) (shortage L R b O) n ≤ (fac (m*x)+2^m)*Surf.Z v L T n := by
  rw [add_mul]
  rw [moment_eq'] at hd ⊢
  refine le_trans ?_ (add_le_add hd (pay_sum hv hL hT h hR ha hz))
  have hm := (fits h hR b (2*K)).meas n
  have hh : Measurable (fun P => fac (a*damage L R b (2*K) O n P) * symHeat v L (1/T) P P) :=
    Measurable.mul (by unfold fac;fun_prop) (phys_meas hv hL (one_div_pos.mpr hT)
      measurable_id measurable_id)
  unfold mass
  rw [← mean_add L hh]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  rw [← add_mul]
  exact mul_le_mul_left (split_weight ha _ _ _ _ O P) _

lemma dominate (hx : 1 ≤ x) (hm : 0 < m) :
    fac (m*x)+2^m ≤ fac (2*(m*x)) := by
  have hx' := (show (2:ℝ) ≤ x+1 by linarith).trans (Real.add_one_le_exp x)
  have ht : (2:ℝ≥0∞)^m ≤ fac (m*x) := by
    rw [fac, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
    exact pow_le_pow_left₀ (by norm_num) (by simpa using ENNReal.ofReal_le_ofReal hx') _
  have hs : 2 ≤ fac (m*x) :=
    le_trans (by simpa using (pow_le_pow_right₀ (a:=(2:ℝ≥0∞)) (by norm_num) hm)) ht
  rw [two_mul (m*x),← fac_mul]
  exact (add_le_add le_rfl ht).trans (by rw [← two_mul];exact mul_le_mul_left hs _)

lemma allowance (hT : 0 < T) (hd : 0 < d) (hi : 0 < strength v)
    (hε : 0 < ε) (hA : 1 ≤ A) (hd' : d ≤ 1)
    (hc : (√T)^3 ≤ θ*d) (hθ : θ ≤ 1) (h₁ : θ ≤ (strength v*ε)^2) :
    1 ≤ d*strength v/T * (ε*(d*(A/√d)^3)) := by
  have h₂ : √T ≤ 1 := by
    by_contra! h
    linarith [one_lt_pow₀ h (by decide : (3:ℕ) ≠ 0),mul_le_mul hθ hd' hd.le zero_le_one]
  have h₃ : T^2 ≤ θ*d := by
    convert le_trans (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg T) 3) h₂) hc using 1
    rw [← pow_succ,show (3+1:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt hT.le]
  have ht : T ≤ strength v*ε*√d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hd.le]
    exact h₃.trans (mul_le_mul_of_nonneg_right h₁ hd.le)
  rw [cubed hd]
  have he : 1 ≤ strength v*ε*√d/T := (one_le_div hT).mpr ht
  refine le_trans he ?_
  rw [show d*strength v/T*(ε*(A^3/√d)) = strength v*ε*√d/T * A^3 by
    field_simp; rw [Real.sq_sqrt hd.le]]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)

end Bulk.Fen
