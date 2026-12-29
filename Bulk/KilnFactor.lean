module

public import Bulk.KilnNear

/-! # Factoring out the tested one-string masses -/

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


def rowmass (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r ε : ℝ) (l : ℕ)
    (E : Paths m j) (U₁ U₂ : Finset Space) (X Y : ι → Space) :=
  ∫⁻ P, (∏ i, weight v L h r ε l E U₁ U₂ (X i) (Y i) (P i)) *
      fac (-pairSum (cross v L h l) P)
    ∂Measure.pi (fun i => room ha L h r (X i) (Y i))

def product (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r ε : ℝ) (l : ℕ)
    (E : Paths m j) (U₁ U₂ : Finset Space) (X Y : ι → Space) :=
  ∏ i, value ha v L h r ε l E U₁ U₂ (X i) (Y i)

lemma separate (F : Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Rows L h r s H b D (k+1) E U₁ U₂ X Y) (l : ℕ) :
    rowmass ha v L h r ε l E U₁ U₂ X Y = product ha v L h r ε l E U₁ U₂ X Y *
      (system F.meas L F.step l (k+1) j).mass (laws ha v L h r ε l E U₁ U₂ X Y) := by
  let : ∀ i, IsFiniteMeasure (room ha L h r (X i) (Y i)) := fun _ => F.finite _ _
  exact ArmExpansion.lintegral_prod_mul (fun i => room ha L h r (X i) (Y i))
    (fun i => meas F.meas L h r ε l E U₁ U₂ (X i) (Y i) (k+1))
    (k:=fun i => value ha v L h r ε l E U₁ U₂ (X i) (Y i)) (fun _ => rfl)
    (fun i => (pos F (e.pair i) l).ne') (fun i => fin F.toFit ε l E U₁ U₂ (X i) (Y i))
    ((system F.meas L F.step l (k+1) j).raw_meas (ι:=ι))

end Bulk.Kiln
