module

public import Bulk.DialMatch
public import Bulk.SpurUniform

/-! # A physical column can be replaced near the prescribed site -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Arcade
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
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {F : Fit ha v C R L h r s A H}
open Dial
variable {D₁ κ₀ : ℝ}


lemma back_eq (F : Fit ha v C R L h r s A H) (q : ℝ) (l : ℕ) (σ π : Perm (Fin n))
    (E : Paths m j) (X Y : Fin n → Space) (hi : Lane.right G S i) (z : Space) :
    Lane.back F q l E G S X Y σ π =
      Lane.back F q l E G S X (Function.update Y (π i) z) σ π := by
  have hm : Lane.mask (Lane.first G X) (Lane.last G Y π) S =
      Lane.mask (Lane.first G X) (Lane.last G (Function.update Y (π i) z) π) S := by
    funext w
    by_cases hw : w ∈ S
    · have hn : π w ≠ π i := by
        intro h
        obtain ⟨u,rfl,hu⟩ := hi
        exact hu ((Subtype.ext (π.injective h) : w = u) ▸ hw)
      simp only [Lane.mask,ite_eq_left hw,Lane.last,Function.update_of_ne hn]
    simp [Lane.mask,hw]
  simp only [Lane.back,hm]

lemma plug (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Fit ha v C R L h r s A H) (q : ℝ) (l : ℕ) (S : Finset G)
    (X Y : Fin n → Space) (σ : Perm (Fin n))
    (hy : torusNorm L (z - Dial.site P u₂) < B) (hz : hazard L h r (k+1) z E ≤ H) :
    Spur.Plug (board F q B P g l E G S X Y σ)
      (fun e => board F q B P g l E G S X (Function.update Y e z) σ)
      (share s C A H/2) u₂ := by
  refine ⟨fun _ => hG.entry ht F q l E S X _ σ,?_,?_,?_,?_⟩
  · intro π i hi
    exact back_eq F q l σ π E X Y hi.1 z
  · intro e w hw i
    simp only [board,table,Function.update_of_ne hw]
  · intro e w hw i d a
    simp only [Rail.Valid,Rail.site,board,table,Function.update_of_ne hw]
  intro e i d t hi he
  refine ⟨hi,?_⟩
  have hb := hG.pos
  simp only [Rail.site,board,table] at he ⊢
  rw [he,Function.update_self]
  exact ⟨hz,by linarith⟩

end Bulk.Arcade
