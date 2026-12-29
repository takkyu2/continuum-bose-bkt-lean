module

public import Bulk.FibreTrace

/-! # An additive error estimate normalized by the zero-winding partition function -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


theorem charge (hL : 0 < L) (hgp : Periodic L G) (hup : Periodic L U)
    (hg : Invariant G) (hgs : star G = G) (hu : star U = U) (q : ℕ) (w : Wind)
    {b a e : ℝ≥0∞} (hd : Dominates G U a)
    (h : mass L 0 (dyadicPow (q+3) U) ≤ b ^ (2^(q+1)) * mass L 0 (dyadicPow (q+3) G))
    (hf : mass L 0 (dyadicPow (q+3) G) ≠ ⊤) (he : (a^2)^2 * b ≤ e^2 + 1) :
    a^2 * mass L w (U*U*rest (q+1) G) ≤
      mass L w (dyadicPow (q+3) G) + e * mass L 0 (dyadicPow (q+3) G) := by
  let E := remainder (a^2) (U*U) (G*G)
  have hE : Split E (G*G) (U*U) (a^2) := hd.sq.remain
  have h₁ := one_cost hL (hgp.mul hgp) (hup.mul hup) (hg.mul hg) (by rw [star_mul,hgs])
    (by rw [star_mul,hu]) q h
  have h₂ := (hE.sq.right (rest q (G*G))).trace L 0
  rw [rest_front] at h₂
  have h₃ : mass L 0 (E*E*rest q (G*G)) ≤ e^2 * mass L 0 (dyadicPow (q+3) G) := by
    apply (ENNReal.add_le_add_iff_right hf).mp
    refine h₂.trans ((mul_le_mul_right h₁ _).trans ?_)
    rw [← mul_assoc]
    exact (mul_le_mul_left he _).trans_eq (by rw [add_mul,one_mul]; rfl)
  have hep : Periodic L E := remain_per (hgp.mul hgp) (hup.mul hup)
  have hes : star E = E := remain_star (by rw [star_mul,hgs]) (by rw [star_mul,hu])
  have hs := step hL hgp hep hg hgs hes q w
  have h₄ := (hE.right (rest (q+1) G)).trace L w
  rw [rest_front] at h₄
  rw [← h₄,add_comm]
  refine add_le_add le_rfl ?_
  apply Chessboard.le_of_pow_le_pow (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,sq (mass L 0 _),← mul_assoc]
  exact hs.trans (mul_le_mul_left h₃ _)

end Bulk.Half.Fibre
