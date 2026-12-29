module

public import Bulk.HalfTrace

/-! # A two-leg trace inequality with an unsymmetrized replacement

Only powers of the original kernel are passed through the bosonic projector.
In particular no equivariance of the tagged kernel is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Bulk.Half
open RareArms Chessboard

section Powers
variable {K : Type*} [Semigroup K]

/-- All the propagators except the two at the midpoint. -/
def rest (q : ℕ) (a : K) := pw a (2^(q+2) - 3)

lemma mul_pw_sq (a : K) (n : ℕ) : pw (a*a) n = pw a n * pw a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pw,ih]
    change pw a 1 * (pw a n * pw a n) = pw a (n+1) * pw a (n+1)
    rw [pw_mul,pw_mul,pw_mul]
    congr 1
    omega

lemma rest_sq (q : ℕ) (a : K) : rest q (a*a) = rest q a * rest q a := mul_pw_sq _ _

lemma dyadic_sq (q : ℕ) (a : K) :
    dyadicPow (q+1) a = dyadicPow q a * dyadicPow q a := by
  rw [dyadicPow,dyadicPow_eq_pw,dyadicPow_eq_pw,mul_pw_sq]

lemma rest_front (q : ℕ) (a : K) :
    a*a*rest q a = dyadicPow (q+2) a := by
  change pw a 1 * pw a (2^(q+2)-3) = _
  rw [pw_mul,dyadicPow_eq_pw]
  congr 1
  have hx := Nat.one_le_two_pow (n:=q)
  rw [pow_add]
  norm_num
  omega

lemma rest_succ (q : ℕ) (a : K) :
    rest (q+1) a = rest q a * dyadicPow (q+2) a := by
  rw [rest,rest,dyadicPow_eq_pw,pw_mul]
  congr 1
  have hx := Nat.one_le_two_pow (n:=q)
  rw [show q+1+2 = q+2+1 by omega, pow_succ,pow_add]
  norm_num
  omega

end Powers

variable {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {n : ℕ}
  {G U : Matrix ν n}

lemma Invariant.powers (hg : Invariant G) (m : ℕ) : Invariant (pw G m) := by
  induction m with
  | zero => exact hg
  | succ m ih => exact hg.mul ih

lemma Invariant.rest (hg : Invariant G) (q : ℕ) : Invariant (Half.rest q G) :=
  hg.powers _

lemma tr_step (hg : Invariant G) (hgs : star G = G) (hu : star U = U) (q : ℕ) :
    tr (U*U*rest (q+1) G) ^ 2 ≤
    tr ((U*U)*(U*U)*rest q (G*G)) * tr (dyadicPow (q+3) G) := by
  let D := dyadicPow (q+2) G
  let R := rest q G
  have hr : Invariant R := hg.rest _
  have hs : star R = R := star_pw hgs _
  have hd : star D = D := by unfold D; rw [dyadicPow_eq_pw]; exact star_pw hgs _
  have hx := tr_cs (U*U*R) D
  rw [star_mul,star_mul,hu,hs,hd] at hx
  have h₁ : tr (R * (U*U) * D) = tr (U*U*rest (q+1) G) := by
    rw [mul_assoc,← tr_rotate hr,rest_succ]
    have he : D * R = R * D := by
      unfold D R rest
      rw [dyadicPow_eq_pw,pw_mul,pw_mul,add_comm (2^(q+2)-1)]
    rw [mul_assoc,he]
  have h₂ : tr (R * (U*U) * (U*U*R)) = tr ((U*U)*(U*U)*rest q (G*G)) := by
    rw [mul_assoc,← tr_rotate hr,rest_sq]
    simp only [mul_assoc,R]
  rw [h₁,h₂] at hx
  rw [dyadic_sq (q+2) G]
  exact hx

lemma short_trace (hg : Invariant G) (hgs : star G = G) (hu : star U = U) (q : ℕ) :
    tr (U*U*rest q G) ^ (2^(q+1)) ≤
    tr (dyadicPow (q+2) U) * tr (dyadicPow (q+2) G) ^ (2^(q+1)-1) := by
  induction q generalizing U G with
  | zero =>
    have h := tr_cs (U*U) (G*G)
    rw [star_mul,star_mul,hu,hgs] at h
    rw [show 2^(0+1)-1 = (1:ℕ) from rfl,pow_one,pow_one]
    exact h
  | succ q ih =>
    have h := tr_step hg hgs hu q
    have h' := ih (hg.mul hg) (by rw [star_mul,hgs]) (U:=U*U) (by rw [star_mul,hu])
    rw [show (2:ℕ)^(q+1+1) = 2 * 2^(q+1) by rw [pow_succ'],pow_mul]
    refine (pow_le_pow_left₀ (by positivity) h (2^(q+1))).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_left h' _).trans (le_of_eq ?_)
    rw [mul_assoc]
    change tr (dyadicPow (q+3) U) *
      (tr (dyadicPow (q+3) G) ^ (2^(q+1)-1) * tr (dyadicPow (q+3) G) ^ 2^(q+1)) = _
    rw [← pow_add]
    have hn := Nat.one_le_two_pow (n:=q+1)
    rw [show 2^(q+1)-1 + 2^(q+1) = 2 * 2^(q+1)-1 by omega]

end Bulk.Half
