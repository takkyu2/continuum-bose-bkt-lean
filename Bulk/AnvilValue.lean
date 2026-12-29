module

public import Bulk.KilnExpand
public import Bulk.DialMatch

/-! # Pair-dependent entries with the same admissible columns -/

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


def entry (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r s H b D ε : ℝ) (l : ℕ)
    (E : Paths m j) (V₁ V₂ : Finset Space) (x y : Space) :=
  if Kiln.Pair L h r s H b D (k+1) E V₁ V₂ x y then
    Kiln.value ha v L h r ε l E V₁ V₂ x y * (capMass h a)⁻¹
  else Lane.value ha v L h r s H l E x y

lemma restore (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ)
    (he : Kiln.Pair L h r s H b D (k+1) E V₁ V₂ x y) :
    capMass h a * entry ha v L h r s H b D ε l E V₁ V₂ x y = Kiln.value ha v L h r ε l E V₁ V₂ x y := by
  rw [entry,ite_eq_left he,mul_left_comm,capMass,ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (crest_pos (duration_pos F.step _))).ne' ENNReal.ofReal_ne_top,mul_one]

lemma bounds (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ) (E : Paths m j)
    (V₁ V₂ : Finset Space) (x y : Space) :
    ENNReal.ofReal (1/2) * Lane.value ha v L h r s H l E x y ≤
      entry ha v L h r s H b D ε l E V₁ V₂ x y ∧
    entry ha v L h r s H b D ε l E V₁ V₂ x y ≤ Lane.value ha v L h r s H l E x y := by
  unfold entry
  split
  · rename_i he
    rw [Lane.value,ite_eq_left he.toLink,← mul_assoc]
    exact ⟨mul_le_mul_left (F.half he l) _,mul_le_mul_left (Kiln.upper F.meas ..) _⟩
  exact ⟨mul_le_of_le_one_left' (by norm_num),le_rfl⟩

end Bulk.Anvil
