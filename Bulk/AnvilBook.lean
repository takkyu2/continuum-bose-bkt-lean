module

public import Bulk.AnvilBoard

/-! # Screened row decomposition for a fixed exterior -/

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


def mass (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r s H ε : ℝ) (l : ℕ)
    (E : Paths m j) (V₁ V₂ : Finset Space) (G : Finset (Fin n))
    (X Y : Fin n → Space) (σ π : Perm (Fin n)) :=
  if Legal L h r s H k E G X Y σ π then
    Kiln.rowmass ha v L h r ε l E V₁ V₂ (first G X) (last G Y π) else 0

def part (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ)
    (E : Paths m j) (V₁ V₂ : Finset Space) (G : Finset (Fin n)) (S : Finset G)
    (X Y : Fin n → Space) (σ π : Perm (Fin n)) :=
  if Legal L h r s H k E G X Y σ π then
    Kiln.piece ha F.meas L F.step r ε l E V₁ V₂ (first G X) (last G Y π) q S else 0

def Valid (L h r s H b D : ℝ) (k : ℕ) (E : Paths m j)
    (V₁ V₂ : Finset Space) (G : Finset (Fin n)) (X Y : Fin n → Space) (σ : Perm (Fin n)) :=
  ∀ π, Legal L h r s H k E G X Y σ π →
    Kiln.Rows L h r s H b D (k+1) E V₁ V₂ (first G X) (last G Y π)

lemma book (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ)
    (hv : Valid L h r s H b D k E V₁ V₂ G U₁ U₂ σ) (π : Perm (Fin n)) :
    let w := fun S : Finset G => part F l E V₁ V₂ G S U₁ U₂ σ π
    let u := mass ha v L h r s H ε l E V₁ V₂ G U₁ U₂ σ π
    (∑ S, w S) = u ∧ ∀ I : Finset G, ∑ S : Finset G with I ⊆ S, w S ≤
      (ENNReal.ofReal (3*q))^I.card * u := by
  by_cases he : Legal L h r s H k E G U₁ U₂ σ π
  · simp only [part,mass,ite_eq_left he]
    obtain ⟨he',hu⟩ := Kiln.expand F (hv π he) l
    exact ⟨he'.symm,hu⟩
  simp [part,mass,he]

end Bulk.Anvil
