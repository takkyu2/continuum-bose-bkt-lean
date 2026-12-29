module

public import Bulk.AvenueRare
public import Bulk.AvenueTune

/-! # A real cycle crosses a positive number of labels per routing site -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Avenue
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


def Feasible (v : Space → ℝ≥0∞) (C R L T r s A H b q D : ℝ) (k : ℕ) :=
  ∀ᶠ j in atTop, ∀ (a : ℕ) (ha : a+1 = (k+1)*(j+1)),
    Loose ha v C R L (Porch.tick T j) r s A H (b/3) q D

lemma physical [Nonempty (Fin n)] (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {y : ℝ} (hh : Tune g p c s C A H ε q y)
    (hb : 0 < B) (hx : B ≤ X) (hl : B ≤ L) (hs : 10*B*((g:ℝ)^f) ≤ L)
    (ht : 45*B ≤ s*√(((k+1:ℕ):ℝ)*(1/T))) (hu : u ≤ B)
    (ha : 0 ≤ α) (ha' : α ≤ 1)
    (he : Avenue.Available hv hL T B X r u H b D α (Road.packing (3*X) B*y) n c k)
    (hc : Feasible v C R L T r s A H b q D k) :
    ENNReal.ofReal (p*vol g f) * Surf.Z v L T n ≤
      ENNReal.ofReal n * Tide.trace hv hL hT (n:=n) (fun π _ => giant (p*vol g f) π) := by
  apply Walk.limit
  filter_upwards [rare hb hx hl hs ha ha' hh.y_pos he,hc] with j hj hq
  obtain ⟨a,ha''⟩ := Nat.exists_eq_succ_of_ne_zero
    (show (k+1)*(j+1) ≠ 0 from by positivity)
  have ht' : 45*B ≤ s*√(duration (Porch.tick T j) a) := by
    rw [Cabin.total ha''.symm,Porch.tick_full];exact ht
  exact mesh hv hL (hq a ha''.symm) hh.base hh.trials hh.pos hh.small (sites hb hL hs ht')
    (by linarith) hu ha ha' hh.unit hh.pay hj

end Bulk.Avenue
