module

public import Bulk.JunctionRate
public import Bulk.JunctionTrace

/-! # A tagged-particle lower bound once the scales have been chosen -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Junction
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
variable {θ ζ y J W₀ : ℝ}


def Paid (v : Space → ℝ≥0∞) (d L T x : ℝ) (n : ℕ) :=
  d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ d*L^3 →
    x ≤ tagMean v L T n (fun i => if x*(n+1) ≤ (i:ℝ) then 1 else 0)

lemma close (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hd : 0 < d)
    (hh : Tune g p c s C θ H ε q y)
    (ha : 1 ≤ A) (hx : A ≤ X) (hl : 10*(A/√d) ≤ L)
    (ht : 45*(A/√d) ≤ s*√(((k+1:ℕ):ℝ)*(1/T)))
    (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hc : Feasible v C R L T r s θ H b q D k)
    (he : ∀ n : ℕ, d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 →
      Avenue.Available hv hL T (A/√d) (X/√d) r (1/√d) H b D α (Road.packing (3*X) A*y) n c k) :
    ∀ n : ℕ, Paid v d L T (fraction A g*√d) n := by
  have hA := zero_lt_one.trans_le ha
  obtain ⟨f,hf,hc'⟩ := cover hh.base hA hd hl
  intro n h₁ h₂
  have h₃ : d*L^3/2 ≤ ((n+1:ℕ):ℝ) := by push_cast;exact h₁
  have h₄ : ((n+1:ℕ):ℝ) ≤ d*L^3 := by push_cast;exact h₂
  have hr := he _ h₃ h₄
  rw [← packing (X:=X) hd hA] at hr
  have h₅ : 0 < A/√d := by positivity
  exact tag hv hL hT (hc' _ h₄) (Avenue.physical (X:=X/√d) (u:=1/√d) hv hL hT hh h₅ (by gcongr)
    (by linarith) hf ht (by gcongr) hα hα' hr hc)

end Bulk.Junction
