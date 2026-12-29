module

public import Bulk.KilnScreen

/-! # Parameters for screening a string against other terminals -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Kiln
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Cabin
variable {q M ξ : ℝ} {U₁ U₂ : Finset Space}


def factor (s C A H : ℝ) := 2*inflation s C A H

lemma factor_pos (s C A H : ℝ) : 0 < factor s C A H := mul_pos two_pos (inflation_pos ..)

structure Plan (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞)
    (C R L h r s A H b M D ε ξ q : ℝ) : Prop extends Fit ha v C R L h r s A H where
  sep : 0 < b
  box_sep : b ≤ L
  radius : 0 < M
  limit : 0 < ε
  rare : 0 < ξ
  small : ξ ≤ 1
  posq : 0 < q
  halfq : q ≤ 1/2
  mean : inflation s C A H * Forge.quota b M D (duration h j) (duration h a) ≤ ε * (ξ/2)
  fee : C*factor s C A H * ε ≤ Activity.allowance q

structure Pair (L h r s H b D : ℝ) (n : ℕ) (E : Paths m j) (U₁ U₂ : Finset Space)
    (x y : Space) : Prop extends Link L h r s H n E x y where
  first : Forge.Fence L b D x (wall L r U₁ x)
  last : Forge.Fence L b D y (wall L r U₂ y)

lemma Plan.fail (F : Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Pair L h r s H b D (k+1) E U₁ U₂ x y) (l : ℕ) :
    ∫⁻ P, dirt L h r ε U₁ U₂ x y P ∂kernel ha v L h r l E x y ≤ ENNReal.ofReal (ξ/2) := by
  have hl := F.large
  rw [total ha] at hl
  have he := dirt_le F.step F.fine hl F.sep F.box_sep F.radius e.first e.last
    (F.smooth e.toLink l) ε
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr F.limit).ne' ENNReal.ofReal_ne_top).mp
  rw [← total ha,← ENNReal.ofReal_mul (inflation_pos ..).le] at he
  rw [← ENNReal.ofReal_mul F.limit.le]
  exact he.trans (ENNReal.ofReal_le_ofReal F.mean)

end Bulk.Kiln
