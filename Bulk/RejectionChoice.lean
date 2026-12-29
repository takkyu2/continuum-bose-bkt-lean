module

public import Bulk.RejectionWays

/-! # The cost of a prescribed choice of rows from distinct spatial sites -/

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


variable {S S₀ : Finset Point} {w : S → Fin n}

def lost (L h B r u H b D ε : ℝ) (O : Point → Space) (k : ℕ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (P : Paths n j) (z : Point) :=
  waste L h B r u H b D ε (O z) k W I π P

def allRows (L B : ℝ) (O : Point → Space) (I : Finset (Fin n)) (P : Paths n j) (z : Point) :=
  pool L B (O z) I P

lemma rows_comparison (F : Fit ha v C R L h r s A H)
    (ht : u ≤ s*√(duration h a)) (O : Point → Space) (ε : ℝ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (B b D : ℝ) (S : Finset Point) (w : S → Fin n) :
    Comparison (j:=j) L h r s H b D ε k W I (univ.image w) π
      (draws L h r s H b D k W I π S (lost L h B r u H b D ε O k W I π) w)
      (draws L h r s H b D k W I π S (allRows L B O I) w) := by
  have hr := ht.trans F.ratio
  rw [Cabin.total ha] at ht
  refine ⟨fun _ he => he.1,?_,?_,?_⟩
  · intro P hp i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    have h₁ := (mem_filter.mp (hp.2 z)).1
    have hx := Hearth.singleton_admit F.step ht hr h₁
    exact (hx _ (mem_singleton_self _)).raise F.step (singleton_subset_iff.mpr hi)
  · intro P hp i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp (hp.2 z)).2
  intro P hp Q e hq
  refine ⟨hq,fun z => ?_⟩
  have h₁ := (mem_filter.mp (hp.2 z)).1
  have hw := hp.1.includes F.step ht hr h₁
  refine mem_filter.mpr ⟨hw,?_⟩
  rw [e.head (hp.1.1.sub hw)]
  exact (mem_filter.mp h₁).2.1.2.1

lemma distinct (hs : Sites L B t S₀ O) (hS : S ⊆ S₀)
    (hp : draws L h r s H b D k W I π S (lost L h B r u H b D ε O k W I π) w P) :
    Function.Injective w := by
  have hx (z : S) : Near L (2*B) O z (Gate.start P (w z)) :=
    (mem_filter.mp (mem_filter.mp (hp.2 z)).1).2.1.2.1
  intro z z' hz
  exact Subtype.ext (hs.unique _ (hS z.property) _ (hS z'.property) _
    (hx z) (by rw [hz];exact hx z'))

end Bulk.Rejection
