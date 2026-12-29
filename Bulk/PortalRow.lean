module

public import Bulk.PortalFull
public import Bulk.SideTotal

/-! # The changed string mass is dominated by the open path integral -/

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


def part (v : Space → ℝ≥0∞) (L h r s H b D : ℝ) (l k : ℕ) (W G : Finset (Fin n))
    (i : Fin n) (z : Space) (π : Perm (Fin n)) (P : Paths n j) :=
  if Largest L h r s H b D k W π P i G then gap v L h l π P (path π i k) z else 0

lemma part_meas {Ω : Type} [MeasurableSpace Ω] (hv : Measurable v)
    (L h r s H b D : ℝ) (l k : ℕ) (W G : Finset (Fin n)) (i : Fin n)
    (π : Perm (Fin n)) {F : Ω → Paths n j} {u₀ : Ω → Space}
    (hf : Measurable F) (hu : Measurable u₀) :
    Measurable (fun w => part v L h r s H b D l k W G i (u₀ w) π (F w)) :=
  Measurable.ite (hf (largest_meas ..)) (gap_meas hv L h l π _ hf hu) measurable_const

lemma cover (F : Fit ha v C R L h r s A H) (l : ℕ)
    (hr : Ready L h r s H b D k W G σ Z A₁) (π : Perm (Fin n)) (i : Fin n)
    (hi : i ∈ G) (z : Space) :
    let Y := Depot.head σ k G Z A₁
    outer v L h l σ k G Z A₁ * Lane.mass ha v L h r s H l Z G Y
        (Function.update (endAt σ k Y) (π i) z) σ π ≤
      Side.inner ha L W G σ Z A₁ (part v L h r s H b D l k W G i z) π := by
  intro Y
  obtain ⟨τ,Q,ht,hp⟩ := hr
  by_cases hu : Legal L h r s H k Z G Y (Function.update (endAt σ k Y) (π i) z) σ π
  · have e : Aligned k W G σ π := ⟨ht.sub,hu.1⟩
    rw [Side.inner,dite_eq_left e,Lane.mass,ite_eq_left hu,head_first,← Depot.integrate F,
      ← lintegral_const_mul _ (Depot.weight_meas F ..)]
    refine lintegral_mono fun M => ?_
    by_cases hh : ∀ i, Inside L r (A₁ i) (group ha A₁ M i)
    · have ha' := largest ht (view ha e Z A₁ M) F.step hp hi hu (fun w => by
        rw [Depot.head,dite_eq_left w.property,fill,read_strip];exact hh w)
      rw [part,ite_eq_left ha']
      exact (full ha e Z A₁ M v L h l ⟨i,hi⟩ z hh).symm.le
    rw [weight_zero hh,mul_zero];exact zero_le
  rw [Lane.mass,ite_eq_right hu,mul_zero];exact zero_le

end Bulk.Portal
