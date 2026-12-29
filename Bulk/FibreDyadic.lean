module

public import Bulk.FibreGram

/-! # Dyadic trace comparison without a sum over winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


lemma per_rest (hL : 0 < L) (hg : Periodic L G) (q : ℕ) : Periodic L (rest q G) :=
  (wrap_pw hL hg _).1

lemma per_pow (hL : 0 < L) (hg : Periodic L G) (q : ℕ) : Periodic L (dyadicPow q G) := by
  rw [dyadicPow_eq_pw]
  exact (wrap_pw hL hg _).1

lemma step (hL : 0 < L) (hgp : Periodic L G) (hup : Periodic L U)
    (hg : Invariant G) (hgs : star G = G) (hu : star U = U) (q : ℕ) (w : Wind) :
    mass L w (U*rest (q+1) G) ^ 2 ≤
    mass L 0 (U*U*rest q (G*G)) * mass L 0 (dyadicPow (q+3) G) := by
  let D := dyadicPow (q+2) G
  let R := rest q G
  have hr : Invariant R := hg.rest _
  have hrp : Periodic L R := per_rest hL hgp _
  have hd' : Periodic L D := per_pow hL hgp _
  have hs : star R = R := star_pw hgs _
  have hd : star D = D := by unfold D; rw [dyadicPow_eq_pw]; exact star_pw hgs _
  have hx := cs hL (hup.mul hrp) hd' w
  rw [star_mul,hu,hs,hd] at hx
  have h₁ : mass L w (R * U * D) = mass L w (U*rest (q+1) G) := by
    rw [mul_assoc,← rotate hL (hup.mul hd') hrp hr,rest_succ]
    have he : D * R = R * D := by
      unfold D R rest
      rw [dyadicPow_eq_pw,pw_mul,pw_mul,add_comm (2^(q+2)-1)]
    rw [mul_assoc,he]
  have h₂ : mass L 0 (R * U * (U*R)) = mass L 0 (U*U*rest q (G*G)) := by
    rw [mul_assoc,← rotate hL (hup.mul (hup.mul hrp)) hrp hr,rest_sq]
    simp only [mul_assoc,R]
  rw [h₁,h₂] at hx
  rw [dyadic_sq (q+2) G]
  exact hx

lemma short (hL : 0 < L) (hgp : Periodic L G) (hup : Periodic L U)
    (hg : Invariant G) (hgs : star G = G) (hu : star U = U) (q : ℕ) :
    mass L 0 (U*U*rest q G) ^ (2^(q+1)) ≤
    mass L 0 (dyadicPow (q+2) U) * mass L 0 (dyadicPow (q+2) G) ^ (2^(q+1)-1) := by
  induction q generalizing U G with
  | zero =>
    have h := cs hL (hup.mul hup) (hgp.mul hgp) 0
    rw [star_mul,star_mul,hu,hgs] at h
    rw [show 2^(0+1)-1 = (1:ℕ) from rfl,pow_one,pow_one]
    exact h
  | succ q ih =>
    have h := step hL hgp (hup.mul hup) hg hgs (by rw [star_mul,hu]) q 0
    have h' := ih (hgp.mul hgp) (hup.mul hup) (hg.mul hg) (by rw [star_mul,hgs]) (U:=U*U) (by rw [star_mul,hu])
    rw [show (2:ℕ)^(q+1+1) = 2 * 2^(q+1) by rw [pow_succ'],pow_mul]
    refine (pow_le_pow_left₀ (by positivity) h (2^(q+1))).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_left h' _).trans (le_of_eq ?_)
    rw [mul_assoc]
    change mass L 0 (dyadicPow (q+3) U) *
      (mass L 0 (dyadicPow (q+3) G) ^ (2^(q+1)-1) * mass L 0 (dyadicPow (q+3) G) ^ 2^(q+1)) = _
    rw [← pow_add]
    have hn := Nat.one_le_two_pow (n:=q+1)
    rw [show 2^(q+1)-1 + 2^(q+1) = 2 * 2^(q+1)-1 by omega]

end Bulk.Half.Fibre
