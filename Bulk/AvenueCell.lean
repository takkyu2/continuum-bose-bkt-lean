module

public import Bulk.WalkLimit
public import Bulk.TurnCells

/-! # Sites of a cubic array with a fixed thermal pitch -/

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


def coord (z : Point) : Fin 3 → ℕ := ![z.1,z.2.1,z.2.2]

def center (B : ℝ) (z : Point) : Space :=
  WithLp.toLp 2 fun i => (10 * (coord z i:ℝ) + 5) * B

lemma coord_bound (hz : z₁ ∈ region g f) (i : Fin 3) : coord z₁ i < g^f := by
  have h := Turn.embed_bounds le_rfl hz
  fin_cases i
  · exact h.1
  · exact h.2.1
  exact h.2.2

lemma different (h : z₁ ≠ z₂) : ∃ i, coord z₁ i ≠ coord z₂ i := by
  by_contra! hh
  exact h (Prod.ext (hh 0) (Prod.ext (hh 1) (hh 2)))

lemma room (hb : 0 < B) (hs : 10*B*((g:ℝ)^f) ≤ L)
    (hz : z₁ ∈ region g f) (i : Fin 3) :
    5*B ≤ center B z₁ i ∧ center B z₁ i ≤ L-5*B := by
  have hn : (coord z₁ i:ℝ) + 1 ≤ (g:ℝ)^f := by exact_mod_cast coord_bound hz i
  change 5*B ≤ (10 * (coord z₁ i:ℝ) + 5)*B ∧ (10 * (coord z₁ i:ℝ) + 5)*B ≤ _
  constructor
  · nlinarith [Nat.cast_nonneg (α:=ℝ) (coord z₁ i)]
  nlinarith [mul_le_mul_of_nonneg_right hn hb.le]

lemma ball (hb : 0 < B) (hs : 10*B*((g:ℝ)^f) ≤ L) (hz : z₁ ∈ region g f) :
    Metric.ball (center B z₁) B ⊆ cell L := by
  intro x hx i
  rw [Metric.mem_ball,dist_eq_norm] at hx
  have ht := (PiLp.norm_apply_le (x-center B z₁) i).trans_lt hx
  change ‖x i - center B z₁ i‖ < B at ht
  rw [Real.norm_eq_abs,abs_lt] at ht
  obtain ⟨h₁,h₂⟩ := room hb hs hz i
  exact ⟨by linarith,by linarith⟩

end Bulk.Avenue
