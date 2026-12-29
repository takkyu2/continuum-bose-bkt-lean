module

public import Bulk.AnvilValue

/-! # Ignoring columns outside the exceptional set -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Anvil
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
open Dial
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {ξ : ℝ} {V₁ V₂ : Finset Space}
    {F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q}


def rest [Fintype ι] [DecidableEq ι] (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q)
    (l : ℕ) (E : Paths m j) (V₁ V₂ : Finset Space) (X Y : ι → Space) (S : Finset ι) :=
  (system F.meas L F.step l (k+1) j).weight
    (fun i => if i ∈ S then Kiln.laws ha v L h r ε l E V₁ V₂ X Y i else Measure.dirac 0)
    (Lane.graph L r Y) q S

variable [Fintype ι] [DecidableEq ι]

lemma masked (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q)
    {X Y : ι → Space} (e : Kiln.Rows L h r s H b D (k+1) E V₁ V₂ X Y)
    (S : Finset ι) (l : ℕ) :
    rest F l E V₁ V₂ X (mask X Y S) S =
      (system F.meas L F.step l (k+1) j).weight
        (Kiln.laws ha v L h r ε l E V₁ V₂ X Y) (Lane.graph L r Y) q S := by
  have h₁ (i : ι) (hi : i ∈ S) : mask X Y S i = Y i := ite_eq_left hi
  let μ := Kiln.laws ha v L h r ε l E V₁ V₂ X Y
  let ν := fun i => if i ∈ S then Kiln.laws ha v L h r ε l E V₁ V₂ X (mask X Y S) i else Measure.dirac 0
  have he : ∀ i ∈ S, ν i = μ i :=
    fun i hi => by simp only [μ,ν,Kiln.laws,ite_eq_left hi,h₁ i hi]
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => Kiln.prob F (e.pair i) l
  let : ∀ i, IsProbabilityMeasure (ν i) := by
    intro i
    by_cases hi : i ∈ S
    · rw [he i hi];infer_instance
    simp only [ν,ite_eq_right hi];infer_instance
  refine (system F.meas L F.step l (k+1) j).restrict ν (graph L r (mask X Y S)) q S he ?_
  intro i hi w hw
  simp only [graph,h₁ i hi,h₁ w hw]

end Bulk.Anvil
