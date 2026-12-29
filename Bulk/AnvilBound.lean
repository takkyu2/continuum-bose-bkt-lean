module

public import Bulk.AnvilBoard

/-! # Uniform minorization after the fee test -/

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


lemma bounded (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ) (E : Paths m j)
    (V₁ V₂ : Finset Space) (S : Finset G) (X Y : Fin n → Space) (σ : Perm (Fin n)) :
    Rail.Bounded (form F B P g l E V₁ V₂ G S X Y σ) (share s C A H/4) := by
  let A₀ := Dial.board F.toFit q B P g l E G S X Y σ
  let A₁ := form F B P g l E V₁ V₂ G S X Y σ
  have hm (i w) : ENNReal.ofReal (1/2) * A₀.val i w ≤ A₁.val i w ∧ A₁.val i w ≤ A₀.val i w := by
    simp only [A₀,A₁,Dial.board,form,table]
    split
    · exact bounds F l E V₁ V₂ _ _
    norm_num
  have he := hG.entry ht F.toFit q l E S X Y σ
  refine ⟨by have := he.pos;linarith,by linarith [he.le],fun i w => (hm i w).2.trans (he.upper ..),?_⟩
  intro i w d e hi
  refine le_trans ?_ (hm i w).1
  refine le_trans ?_ (mul_le_mul_right (he.lower i w d e hi) _)
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end Bulk.Anvil
