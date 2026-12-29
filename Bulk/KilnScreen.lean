module

public import Bulk.ForgeBudget
public import Bulk.DepotJoint

/-! # Discarding high-cost strings against fixed terminal sets -/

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


def wall (L r : ℝ) (U : Finset Space) (x : Space) :=
  U.filter fun p => p ≠ x ∧ torusNorm L (p-x) ≤ 7*r

def Safe (L h r ε : ℝ) (U₁ U₂ : Finset Space) (x y : Space) (P : Paths n j) :=
  Forge.fee L h (wall L r U₁ x) (wall L r U₂ y) P ≤ ENNReal.ofReal ε

lemma safe_meas (L h r ε : ℝ) (U₁ U₂ : Finset Space) (x y : Space) (n j : ℕ) :
    MeasurableSet {P : Paths n j | Safe L h r ε U₁ U₂ x y P} :=
  measurableSet_le (Forge.fee_meas _ _ _ _ _ _) measurable_const

def clean (L h r ε : ℝ) (U₁ U₂ : Finset Space) (x y : Space) (P : Paths n j) : ℝ≥0∞ :=
  if Safe L h r ε U₁ U₂ x y P then 1 else 0

def dirt (L h r ε : ℝ) (U₁ U₂ : Finset Space) (x y : Space) (P : Paths n j) : ℝ≥0∞ :=
  if Safe L h r ε U₁ U₂ x y P then 0 else 1

lemma clean_meas (L h r ε : ℝ) (U₁ U₂ : Finset Space) (x y : Space) (n j : ℕ) :
    Measurable (clean (n:=n) (j:=j) L h r ε U₁ U₂ x y) :=
  Measurable.ite (safe_meas ..) measurable_const measurable_const

lemma dirt_meas (L h r ε : ℝ) (U₁ U₂ : Finset Space) (x y : Space) (n j : ℕ) :
    Measurable (dirt (n:=n) (j:=j) L h r ε U₁ U₂ x y) :=
  Measurable.ite (safe_meas ..) measurable_const measurable_const

lemma dirt_le (hh : 0 < h) (hf : h ≤ 1) (hl : 2*√(1+n*duration h j) < L)
    (hb : 0 < b) (hL : b ≤ L) (hm : 0 < M)
    (h₁ : Forge.Fence L b D x (wall L r U₁ x)) (h₂ : Forge.Fence L b D y (wall L r U₂ y))
    {μ : Measure (Paths n j)} (hp : Smooth L h B x y μ) (ε : ℝ) :
    ENNReal.ofReal ε * ∫⁻ P, dirt L h r ε U₁ U₂ x y P ∂μ ≤
      ENNReal.ofReal B * ENNReal.ofReal (Forge.quota b M D (duration h j) (n*duration h j)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (lintegral_mono fun P => ?_) (Forge.average hh hf hl hb hL hm h₁ h₂ hp)
  unfold dirt Safe
  split
  · rw [mul_zero];exact zero_le
  rename_i he
  exact (mul_one _).trans_le (le_of_not_ge he)

end Bulk.Kiln
