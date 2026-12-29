module

public import Bulk.CurrentMean

/-! # Balancing the cost of the returns, the end of the chain and the excursions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}

lemma absorb {E D A X : ℝ≥0∞}
    (hA : A = k*u) (ha : A ≠ 0) (ha' : A ≠ ∞)
    (hH : 4*H ≤ M) (hD : D ≤ M) (he : 16*E ≤ A) (hw : 16*(E*w) ≤ 1)
    (hx : A * X ≤ A*H*V +
      (2*(E*(D*V+2*(M*V))) + 2*u*(k*(E*w*(2*(M*V)))))) : X ≤ M*V := by
  apply (ENNReal.mul_le_mul_iff_right ha ha').mp
  apply (ENNReal.mul_le_mul_iff_right (by simp : (16:ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp
  refine (mul_le_mul_right hx 16).trans ?_
  have h₁ := mul_le_mul_right (mul_le_mul_right (mul_le_mul_left hH V) A) 4
  have h₂ := mul_le_mul_right (mul_le_mul' he
    (add_le_add (mul_le_mul_left hD V) (le_refl (2*(M*V)))) ) 2
  have h₃ := mul_le_mul_right (mul_le_mul_left hw (M*V)) (4*A)
  refine le_trans (le_of_eq ?_) ((add_le_add h₁ (add_le_add h₂ h₃)).trans ?_)
  · rw [hA];ring
  refine le_trans ?_ (mul_le_mul_left (by norm_num : (14:ℝ≥0∞) ≤ 16) (A*(M*V)))
  exact le_of_eq (by ring)

end Bulk.Current
