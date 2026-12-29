module

public import Bulk.RejectionIntegral
public import Bulk.RejectionView

/-! # The numerator and denominator in a fixed chart -/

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


variable {U₀ V₀ : Paths n j → Prop}

structure Comparison (L h r s H b D ε : ℝ) (k : ℕ) (W I G : Finset (Fin n))
    (π : Perm (Fin n)) (U₀ V₀ : Paths n j → Prop) : Prop where
  top : ∀ P, U₀ P → Peak L h r s H b D k W π P I
  rows : ∀ P, U₀ P → Admit L h r s H b D k W π P G
  bad : ∀ P, U₀ P → ∀ i ∈ G, ¬Low L h r ε k I π P i
  keep : ∀ P, U₀ P → ∀ Q, Echo k W G π π P Q → Peak L h r s H b D k W π Q I → V₀ Q

def restrict (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n))
    (U₀ : Paths n j → Prop) (P : Paths n j) :=
  if U₀ P then Harbor.full v L h l π P else 0

lemma restrict_meas (hv : Measurable v) (L h : ℝ) (l : ℕ) (π : Perm (Fin n))
    (hu : MeasurableSet {P | U₀ P}) :
    Measurable (restrict v L h l π U₀) :=
  Measurable.ite hu (Harbor.full_meas hv L h l j π) measurable_const

variable (H₀ : Comparison L h r s H b D ε k W I G π U₀ V₀)
    (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (A₁ : G → Space)
    (hp : View k W G σ (Depot.head σ k G Z A₁) (endAt σ k (Depot.head σ k G Z A₁)) Z π P)
    (hu : U₀ P)

include H₀ hp hu

lemma Comparison.numerator (v : Space → ℝ≥0∞) (l : ℕ) (N : G → Vec Space a) :
    let Y₀ := last G (endAt σ k (Depot.head σ k G Z A₁)) π
    restrict v L h l π U₀ (fill ha e Z A₁ N) ≤
      outer v L h l σ k G Z A₁ *
        (if dirty L h r ε (origins I P) (terminals k I π P) A₁ Y₀ (group ha A₁ N)
          then Depot.weight ha v L h r l Z A₁ Y₀ N else 0) := by
  intro Y₀
  unfold restrict
  split
  · rename_i he
    have hi := confined ha e Z A₁ N (H₀.rows _ he)
    refine le_of_eq ((Depot.full ha e Z A₁ N v L h l hi).trans ?_)
    apply congrArg (outer v L h l σ k G Z A₁ * ·)
    symm
    apply ite_eq_left
    have hw := view ha e Z A₁ N
    have hx := H₀.top _ hu
    have hE := grow (hp.echo hw) (hx.2 _ (H₀.rows _ hu)) hx.1.sub
    intro i
    have hn := H₀.bad _ he i i.property
    rw [Low,heads hE,tails hE,hw.origin _ i.property,hw.dest _ i.property,
      Depot.head,dite_eq_left i.property,fill,read_strip] at hn
    exact hn
  exact bot_le

lemma Comparison.denominator (hh : 0 < h) (v : Space → ℝ≥0∞) (l : ℕ) (N : G → Vec Space a) :
    let Y₀ := last G (endAt σ k (Depot.head σ k G Z A₁)) π
    outer v L h l σ k G Z A₁ * Depot.weight ha v L h r l Z A₁ Y₀ N ≤
      restrict v L h l π V₀ (fill ha e Z A₁ N) := by
  intro Y₀
  by_cases hi : ∀ i, Inside L r (A₁ i) (group ha A₁ N i)
  · have hx := H₀.top _ hu
    have hg := H₀.rows _ hu
    have hw := hp.echo (view ha e Z A₁ N)
    have he := carry hx hh hw (hx.2 _ hg) (admit_fill ha e Z A₁ N hp hg hi)
    rw [restrict,ite_eq_left (H₀.keep _ hu _ hw he)]
    exact (Depot.full ha e Z A₁ N v L h l hi).symm.le
  rw [weight_zero hi, mul_zero]
  exact bot_le

end Bulk.Rejection
