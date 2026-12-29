module

public import Bulk.PortalJoint
public import Bulk.AtriumScore

/-! # An integrated bound for all opened columns in a fixed exterior -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Portal
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
open Side
variable {A₁ : G → Space}


lemma all (F : Fit ha v C R L h r s A H) (l : ℕ)
    (hr : Ready L h r s H b D k W G σ Z A₁) :
    let Y := Depot.head σ k G Z A₁
    outer v L h l σ k G Z A₁ * (∫⁻ z, Atrium.moveMass ha v L h r s H l Z G Y
      (endAt σ k Y) σ z ∂Half.box L) ≤
      ∑ π, Side.inner ha L W G σ Z A₁ (Portal.joint v L h r s H b D l k W G) π := by
  intro Y
  have he (z) := sum_le_sum (s:=univ) fun π _ =>
    sum_le_sum (s:=G) fun i hi => cover F l hr π i hi z
  simp only [← mul_sum] at he
  have hp := lintegral_mono (μ:=Half.box L) he
  have hm (π) := Finset.measurable_sum G fun i _ =>
    inner_meas ha F.meas L h r s H b D l W i π Z A₁
  rw [lintegral_finsetSum _ (fun π _ => hm π)] at hp
  refine le_trans (le_trans ?_ hp) ?_
  · exact lintegral_const_mul_le _ _
  exact le_of_eq (sum_congr rfl fun π _ => switch ha F.meas L h r s H b D l W π Z A₁)

end Bulk.Portal
