module

public import Bulk.HearthRisk
public import Bulk.GaugeIntegral

/-! # Imposing the test under the integral over physical positions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Smith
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
variable {A₁ : G → Space} {O : Point → Space}
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}
open Hearth Gauge
variable {V₁ V₂ : Finset Space} {ξ : ℝ}


def screen (L h r ε : ℝ) (V₁ V₂ : Finset Space) (X Y : ι → Space)
    (P : ι → Paths n j) :=
  ∀ i, Kiln.Safe L h r ε V₁ V₂ (X i) (Y i) (P i)

lemma screen_meas [Fintype ι] (L h r ε : ℝ) (V₁ V₂ : Finset Space) (X Y : ι → Space) (n j : ℕ) :
    MeasurableSet {P : ι → Paths n j | screen L h r ε V₁ V₂ X Y P} :=
  Survive.measurableSet_forall_fin fun i =>
    (Kiln.safe_meas L h r ε V₁ V₂ (X i) (Y i) n j).preimage (measurable_pi_apply i)

lemma density [Fintype ι] [DecidableEq ι] (F : Fit ha v C R L h r s A H) (l : ℕ) (E : Paths m j)
    (ε : ℝ) (V₁ V₂ : Finset Space) (X Y : ι → Space) :
    Kiln.rowmass ha v L h r ε l E V₁ V₂ X Y =
      ∫⁻ M, if screen L h r ε V₁ V₂ X Y (group ha X M)
        then Depot.weight ha v L h r l E X Y M else 0 ∂Measure.pi fun _ => volumeRow L a := by
  have hm : Measurable (fun P : ι → Paths (k+1) j =>
      if screen L h r ε V₁ V₂ X Y P then joint v L h l E P else 0) :=
    Measurable.ite (screen_meas ..) (joint_meas F.meas L F.step ..) measurable_const
  refine Eq.trans ?_ ((Depot.all F X Y hm).trans ?_)
  · refine lintegral_congr fun P => ?_
    by_cases he : screen L h r ε V₁ V₂ X Y P
    · simp only [Kiln.weight,Kiln.weighted,Kiln.clean,ite_eq_left (he _),one_mul,ite_eq_left he,Depot.joint]
    rw [ite_eq_right he]
    unfold screen at he
    obtain ⟨i,hi⟩ := not_forall.mp he
    rw [prod_eq_zero (mem_univ i) (by simp [Kiln.weight,Kiln.weighted,Kiln.clean,hi]),zero_mul]
  refine lintegral_congr fun M => ?_
  rw [mul_ite,mul_zero]
  rfl

end Bulk.Smith
