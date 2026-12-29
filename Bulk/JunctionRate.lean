module

public import Bulk.JunctionFeasible

/-! # Scale invariant geometric constants for the marked estimate -/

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


lemma packing (hd : 0 < d) (ha : 0 < A) :
    Road.packing (3*(X/√d)) (A/√d) = Road.packing (3*X) A := by
  unfold Road.packing
  congr 1
  field_simp

lemma room (hd : 0 < d) (ht : 0 < t) (hw : 1 ≤ W₀) (he : t*d ≤ 1)
    (hx : 5*W₀+3*A ≤ 2*X) :
    5*(W₀*√t)+3*(A/√d) ≤ 2*(X/√d) := by
  have h₁ := ceiling ht hd he
  calc
    _ ≤ 5*(W₀*(1/√d))+3*(A/√d) := by
      have : 0 ≤ W₀ := by linarith
      gcongr
    _ = (5*W₀+3*A)/√d := by ring
    _ ≤ 2*(X/√d) := by rw [← mul_div_assoc];gcongr

lemma rate {C' : ℝ} (hc : 0 < C) (hC : 0 < C') (hζ : 0 < ζ)
    (hθ : 0 < θ) (hq : 0 < q) (hD : 1 ≤ D) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ {d T t b : ℝ},
      0 < d → d ≤ d₀ → 0 < T → (√T)^3 ≤ θ*d → 0 < t → t*d ≤ 1 →
      0 < b → d*b^3 = ζ → Inward.rate C C' (b/3) (1/T) t ≤ Haven.price q D := by
  obtain ⟨d₀,h₀,he⟩ := small_rate hc hC (show 0 < ζ/27 by positivity)
    (Haven.price_pos hq (zero_lt_one.trans_le hD)) hθ
  refine ⟨d₀,h₀,?_⟩
  intro d T t b hd hd' ht ht' hu hu' hb he'
  exact he hd hd' ht ht' hu hu' (by positivity) (by rw [← he'];exact le_of_eq (by ring))

end Bulk.Junction
