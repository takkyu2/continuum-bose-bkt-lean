module

public import Bulk.AnvilMask

/-! # A terminal-tested matching board -/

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


def back (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ) (E : Paths m j)
    (V₁ V₂ : Finset Space)
    (G : Finset (Fin n)) (S : Finset G) (X Y : Fin n → Space) (σ π : Perm (Fin n)) :=
  let P := first G X
  let Q := mask P (last G Y π) S
  if Agree G σ π then
    (capMass h a)^G.card * rest F l E V₁ V₂ P Q S else 0

lemma unchanged (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ) (E : Paths m j)
    (V₁ V₂ : Finset Space)
    (X Y : Fin n → Space) (σ : Perm (Fin n))
    (he : ∀ i, ¬right G S i → π i = τ i) :
    back F l E V₁ V₂ G S X Y σ π = back F l E V₁ V₂ G S X Y σ τ := by
  have hg : Agree G σ π ↔ Agree G σ τ := by
    have hh (i : Fin n) (hi : i ∉ G) : ¬right G S i := by
      rintro ⟨w,rfl,_⟩
      exact hi w.property
    exact forall_congr' fun i => forall_congr' fun hi => by rw [he i (hh i hi)]
  have hm : mask (first G X) (last G Y π) S = mask (first G X) (last G Y τ) S := by
    funext i
    unfold mask last
    split
    · rename_i hi
      rw [he i.val (by
        rintro ⟨w,hw,hw'⟩
        exact hw' ((Subtype.ext hw : w = i).symm ▸ hi))]
    rfl
  simp only [back,hm,hg]

def form (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q)
    (B P : ℝ) (g l : ℕ) [NeZero g] (E : Paths m j) (V₁ V₂ : Finset Space) (G : Finset (Fin n))
    (S : Finset G) (X Y : Fin n → Space) (σ : Perm (Fin n)) : Rail.Board (Fin n) g :=
  { Dial.board F.toFit q B P g l E G S X Y σ with
    val := fun i w => if i ∈ G then entry ha v L h r s H b D ε l E V₁ V₂ (X i) (Y w) else 1
    back := Anvil.back F l E V₁ V₂ G S X Y σ
    same := fun _ _ he => unchanged F l E V₁ V₂ X Y σ (fun i hi => he i fun h => hi h.1) }

end Bulk.Anvil
