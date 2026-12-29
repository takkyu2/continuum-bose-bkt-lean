module

public import Bulk.SmithGrid

/-! # Strong rows that fail the extra test and a stable upper bound on their number -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rejection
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

def waste (L h B r u H b D ε : ℝ) (o : Space) (k : ℕ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (P : Paths n j) :=
  (Road.strong L h B r u H b D o (k+1) π P W).filter fun i => ¬Low L h r ε k I π P i

def pool (L B : ℝ) (o : Space) (I : Finset (Fin n)) (P : Paths n j) :=
  I.filter fun i => torusNorm L (Gate.start P i-o) < 2*B

lemma waste_meas (L h B r u H b D ε : ℝ) (o : Space) (k : ℕ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (i : Fin n) :
    MeasurableSet {P : Paths n j | i ∈ waste L h B r u H b D ε o k W I π P} := by
  simp only [waste,Road.strong,mem_filter,mem_univ,true_and,Set.ofPred_and]
  exact ((fits_meas ..).inter (light_meas ..)).inter (low_meas L h r ε k I π i).compl

lemma pool_meas (L B : ℝ) (o : Space) (I : Finset (Fin n)) (i : Fin n) :
    MeasurableSet {P : Paths n j | i ∈ pool L B o I P} := by
  simp only [pool,mem_filter,Set.ofPred_and]
  have hi : Measurable (fun P : Paths n j => Gate.start P i) := by unfold Gate.start;fun_prop
  exact (Quay.constant _).inter (measurableSet_lt (Quay.distance hi measurable_const L) measurable_const)

lemma split (L h B r u H b D ε : ℝ) (o : Space) (k : ℕ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (P : Paths n j) :
    (ready L h B r u H b D ε o k W I π P).card +
      (waste L h B r u H b D ε o k W I π P).card =
      (Road.strong L h B r u H b D o (k+1) π P W).card := by
  exact card_filter_add_card_filter_not ..

lemma cap (F : Fit ha v C R L h r s A H) (hd : 0 ≤ D) (hb : 45*B ≤ r)
    (hp : Peak L h r s H b D k W π P I) (o : Space) :
    ((pool L B o I P).card:ℝ) ≤ D := by
  let Y := stop π P (k+1)
  have ht (i : Fin n) (hi : i ∈ pool L B o I P) : torusNorm L (Y i-o) ≤ r+2*B := by
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    have he := (hp.1 i hi).near
    rw [← Cabin.total ha] at he
    exact (triangle L (Y i) (Gate.start P i) o).trans (add_le_add (he.trans F.ratio) hx.le)
  rcases (pool L B o I P).eq_empty_or_nonempty with h₀|⟨i,hi⟩
  · rwa [h₀,card_empty,Nat.cast_zero]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hp.1 i (mem_filter.mp hi).1).light.2.2.2
  intro w hw
  refine mem_filter.mpr ⟨hp.1.sub (mem_filter.mp hw).1,?_⟩
  have hh := triangle L (Y w) o (Y i)
  rw [Choice.torusNorm_sub_comm L o (Y i)] at hh
  change torusNorm L (Y w - Y i) ≤ 5*r
  linarith only [hh,ht i hi,ht w hw,hb,F.reach,F.guard.radius]

end Bulk.Rejection
