module

public import Bulk.DialBoard

/-! # Available weight for the eight direction and endpoint choices -/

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


lemma Grid.entry (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Fit ha v C R L h r s A H) (q : ℝ) (l : ℕ) (E : Paths m j) (S : Finset G)
    (X Y : Fin n → Space) (σ : Perm (Fin n)) :
    Rail.Bounded (board F q B P g l E G S X Y σ) (share s C A H/2) := by
  have hc := share_pos s C A H
  refine ⟨by positivity,by linarith [show share s C A H ≤ 1 from min_le_right ..],?_,?_⟩
  · intro i w
    simp only [board,table]
    split
    · exact ceiling F _ _ _ _
    exact le_rfl
  intro i w d e hi
  have hx := from_home hi.1
  have hh := (hG.close 0 ((board F q B P g l E G S X Y σ).home i,Rail.direction d)
    e hx hi.2.2).1
  obtain ⟨u,rfl,_⟩ := hi.1.1
  simp only [board,table,ite_eq_left u.property,show 8*(share s C A H/2) = 4*share s C A H by ring]
  refine floor_value F _ ⟨?_,hi.1.2.1,hi.2.1⟩
  rw [← Cabin.total ha]
  exact hh.trans ht

def Grid.observe (hG : Grid g L B P) (F : Fit ha v C R L h r s A H) (q : ℝ)
    (l : ℕ) (E : Paths m j) (S : Finset G) (X Y : Fin n → Space) (σ : Perm (Fin n)) (z : Space) :
    Rail.Reading (board F q B P g l E G S X Y σ) z where
  cost i j := if i ∈ G then cost L z (X i) (Y j) else 0
  entry i := -cost L z (site P ((board F q B P g l E G S X Y σ).home i)) (X i)
  exit u i := cost L z (site P u) (Y i)
  split i w d e hi := by
    have hh := (hG.close z ((board F q B P g l E G S X Y σ).home i,Rail.direction d)
      e (from_home hi.1) hi.2.2).2
    obtain ⟨u,rfl,_⟩ := hi.1.1
    rw [ite_eq_left u.property]
    exact hh

end Bulk.Dial
