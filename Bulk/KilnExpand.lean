module

public import Bulk.KilnFactor

/-! # A uniform expansion for all tested rows -/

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
variable {F : Plan ha v C R L h r s A H b M D ε ξ q}
variable {X Y : ι → Space}
variable [Fintype ι] [DecidableEq ι]


def piece (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v) (L : ℝ) (hh : 0 < h)
    (r ε : ℝ) (l : ℕ) (E : Paths m j) (U₁ U₂ : Finset Space) (X Y : ι → Space)
    (q : ℝ) (S : Finset ι) :=
  product ha v L h r ε l E U₁ U₂ X Y *
    (system hv L hh l (k+1) j).weight (laws ha v L h r ε l E U₁ U₂ X Y) (Lane.graph L r Y) q S

theorem expand (F : Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Rows L h r s H b D (k+1) E U₁ U₂ X Y) (l : ℕ) :
    rowmass ha v L h r ε l E U₁ U₂ X Y =
      ∑ S, piece ha F.meas L F.step r ε l E U₁ U₂ X Y q S ∧
    ∀ U : Finset ι, ∑ S : Finset ι with U ⊆ S,
      piece ha F.meas L F.step r ε l E U₁ U₂ X Y q S ≤
      (ENNReal.ofReal (3*q))^U.card * rowmass ha v L h r ε l E U₁ U₂ X Y := by
  let μ := laws ha v L h r ε l E U₁ U₂ X Y
  let V := system F.meas L F.step l (k+1) j
  let G := Lane.graph L r Y
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => prob F (e.pair i) l
  have ht (i) : ∀ᵐ P ∂μ i,
      ENNReal.ofReal (C*factor s C A H) *
        Forge.fee L h (wall L r U₁ (X i)) (wall L r U₂ (Y i)) P ≤ ENNReal.ofReal (Activity.allowance q) := by
    filter_upwards [supported ha F.meas L h r ε l E U₁ U₂ (X i) (Y i)] with P hP
    refine le_trans (mul_le_mul_right hP.2 _) ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg F.guard.pos.le (factor_pos ..).le)]
    exact ENNReal.ofReal_le_ofReal F.fee
  have hs := Forge.budget (N:=μ) F.meas F.guard F.step l G F.posq F.halfq
    (fun i => smooth F (e.pair i) l) (fun i => (e.near F.toFit i).1)
      (fun i => (e.near F.toFit i).2) ht
  obtain ⟨he,hu⟩ := Haven.expand_good V μ G (apart F e l) F.posq F.halfq hs
  rw [separate F e l]
  constructor
  · simp only [piece,← Finset.mul_sum]
    exact congrArg (_ * ·) he
  intro U
  simp only [piece,← Finset.mul_sum]
  rw [mul_left_comm ((ENNReal.ofReal (3*q))^U.card)]
  exact mul_le_mul_right (hu U) _

end Bulk.Kiln
