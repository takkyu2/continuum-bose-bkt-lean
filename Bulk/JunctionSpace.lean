module

public import Bulk.AvenuePhysical

/-! # A dilute spacing and a confinement radius larger than the interaction range -/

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


lemma spacing (hζ : 0 < ζ) (hd : 0 < d) (h : d ≤ (1/ζ)^2) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/√d ∧ d*b^3 = ζ := by
  let b := (ζ/d) ^ ((3:ℕ):ℝ)⁻¹
  have hb : 0 < b := by unfold b;positivity
  have he : b^3 = ζ/d := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have he' : d*b^3 = ζ := by rw [he];field_simp
  refine ⟨b,hb,?_,he'⟩
  have ht := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity),le_div_iff₀ (by positivity)] at ht
  rw [le_div_iff₀ (by positivity)]
  by_contra! hh
  have hh' := pow_lt_pow_left₀ hh zero_le_one (by decide : (3:ℕ) ≠ 0)
  rw [one_pow,mul_pow,pow_succ (√d),Real.sq_sqrt hd.le] at hh'
  linarith [show b^3*(d*√d) = √d*ζ by rw [← he'];ring]

lemma radius (hr : 0 < R) (hd : 0 < d) (ht : 0 < t) (hW : 1 ≤ W₀)
    (hl : δ/2 ≤ t*d) (h : d ≤ δ/(2*R^2)) : R ≤ W₀*√t := by
  have h₁ : R^2 ≤ t := by
    rw [le_div_iff₀ (by positivity)] at h
    apply le_of_mul_le_mul_right _ hd
    linarith
  have h₂ := Real.sqrt_le_sqrt h₁
  rw [Real.sqrt_sq hr.le] at h₂
  exact h₂.trans (le_mul_of_one_le_left (by positivity) hW)

end Bulk.Junction
