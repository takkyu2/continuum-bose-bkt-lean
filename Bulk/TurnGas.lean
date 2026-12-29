module

public import Bulk.PruneDensity
public import Bulk.PruneSymmetry
public import Bulk.TurnKernel

/-! # The one-point activities and frozen rows on a common index set -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn

open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}

open Prune

def zone (s : ℝ) (I : Finset (Fin n)) (A : Fin n → Space) (i : Fin n) :=
  if i ∈ I then {x : Space | ‖x - A i‖ ≤ 6*s} else univ

lemma zone_meas (s : ℝ) (I : Finset (Fin n)) (A : Fin n → Space) (i : Fin n) :
    MeasurableSet (zone s I A i) := by
  unfold zone
  split
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact MeasurableSet.univ

lemma in_zone (I : Finset (Fin n)) (i : Fin n) (x : Space)
    (h : law X G T A B y ω i x ≠ 0) : x ∈ zone X.s I A i := by
  unfold zone
  split
  · unfold law at h
    split at h
    · rename_i he;exact he.1.near_start
    · exact absurd rfl h
  exact mem_univ _

lemma law_zone (I : Finset (Fin n)) (i : Fin n) :
    (volume.withDensity (law X G T A B y ω i)) (zone X.s I A i) =
      ∫⁻ z, law X G T A B y ω i z := by
  rw [withDensity_apply _ (zone_meas _ _ _ _),← lintegral_indicator (zone_meas _ _ _ _)]
  refine lintegral_congr fun z => ?_
  by_cases he : law X G T A B y ω i z = 0
  · simp [indicator,he]
  · exact indicator_of_mem (in_zone I i z he) _

variable (h : Good X H j) (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)

def gas (σ S₁ S₂ : Finset (Fin n)) (A B y : Fin n → Space) (ω : Inner (Fin n) j) :
    (matrix h hU σ S₁ S₂ A B y ω).Gas where
  lawAt π := active (G \ (S₁ ∪ S₂)) X.L X.r₀
    (law X G (S₁ ∪ S₂) A (B ∘ π) y ω) (lintegral_law_le h.toScales)
  S := zone X.s (G \ (S₁ ∪ S₂)) A
  sets := zone_meas _ _ _
  row π τ i hi := by
    rw [active_mu,active_mu]
    rw [law_end h (B := B ∘ π) i,law_end h (B := B ∘ τ) i,Function.comp_apply,
      Function.comp_apply,hi]
  common _ _ := active_common
  single π i := by
    rw [active_mu]
    change _ = if i ∈ G \ (S₁ ∪ S₂) then single X G (S₁ ∪ S₂) A y ω i (B (π i)) else 1
    by_cases hi : i ∈ G \ (S₁ ∪ S₂)
    · rw [if_pos hi,if_pos hi,law_zone,law_end h (B := B ∘ π) i]
      rfl
    · simp [hi,zone]

lemma gas_total (hv : Measurable X.v) (π : Perm (Fin n)) :
    (gas h hU σ S₁ S₂ A B y ω).total π =
      weight X U σ G S₁ S₂ A (B ∘ π) y ω *
        ∫⁻ x, exclusionDensity X.L X.r₀
          (fun i : (G \ (S₁ ∪ S₂) : Finset (Fin n)) =>
            law X G (S₁ ∪ S₂) A (B ∘ π) y ω i) x := by
  refine congrArg (weight X U σ G S₁ S₂ A (B ∘ π) y ω * ·) ?_
  exact active_integral (A := zone X.s (G \ (S₁ ∪ S₂)) A) (I := G \ (S₁ ∪ S₂))
    (f := law X G (S₁ ∪ S₂) A (B ∘ π) y ω) (lintegral_law_le h.toScales) (fun i => law_measurable hv i)
    X.L X.r₀ (zone_meas X.s (G \ (S₁ ∪ S₂)) A) (fun i hi => if_neg hi) (fun i _ => in_zone _ i)

end Bulk.Turn
