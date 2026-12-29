module

public import Bulk.DialSites

/-! # Physical entries and boundary factors for the cyclic grid -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dial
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


def board (F : Fit ha v C R L h r s A H) (q B P : ℝ) (g l : ℕ) [NeZero g]
    (E : Paths m j) (G : Finset (Fin n)) (S : Finset G) (X Y : Fin n → Space)
    (σ : Perm (Fin n)) : Rail.Board (Fin n) g where
  home i := Turn.embed g (Lane.home L B (region g 1) (Avenue.center P) (X i))
  start := (table F q B l E (region g 1) (Avenue.center P) G S X Y σ).startOK
  stop u i := hazard L h r (k+1) (Y i) E ≤ H ∧ torusNorm L (Y i-site P u) < 23*B
  val := (table F q B l E (region g 1) (Avenue.center P) G S X Y σ).val
  back := back F q l E G S X Y σ
  same := (table F q B l E (region g 1) (Avenue.center P) G S X Y σ).invariant

lemma total (F : Fit ha v C R L h r s A H) (q B P : ℝ) (g l : ℕ) [NeZero g]
    (E : Paths m j) (S : Finset G) (X Y : Fin n → Space) (σ π : Perm (Fin n)) :
    Rail.total (board F q B P g l E G S X Y σ) π = piece F q l E G S X Y σ π :=
  exact_mass F q B l E (region g 1) (Avenue.center P) S X Y σ π

lemma from_home (hi : (board F q B P g l E G S U₁ U₂ σ).start i) :
    torusNorm L (U₁ i-site P ((board F q B P g l E G S U₁ U₂ σ).home i)) < 2*B := by
  have hh : Rail.index (Turn.embed g (Lane.home L B (region g 1) (Avenue.center P) (U₁ i))) =
      Lane.home L B (region g 1) (Avenue.center P) (U₁ i) :=
    Turn.unpack_embed (by simp : g^1 ≤ g) hi.2.2.1
  simp only [board,site,hh]
  exact hi.2.2.2

end Bulk.Dial
