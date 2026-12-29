module

public import Bulk.AvenuePhysical

/-! # How many routing sites fit in a large box -/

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


def fraction (A : ℝ) (g : ℕ) := 1/(10*A*g)^3

lemma fraction_pos (hA : 0 < A) (hg : 1 < g) : 0 < fraction A g := by
  unfold fraction;positivity

lemma cover (hg : Calibrated g p) (hA : 0 < A) (hd : 0 < d)
    (hl : 10*(A/√d) ≤ L) :
    ∃ f : ℕ, 10*(A/√d)*(g:ℝ)^f ≤ L ∧
      ∀ n : ℕ, (n:ℝ) ≤ d*L^3 → fraction A g*√d*n ≤ p*vol g f := by
  have hb : 1 < g := by have := hg.bpos;omega
  have hb' : (1:ℝ) < g := by exact_mod_cast hb
  have hr : 1 ≤ L/(10*(A/√d)) := (one_le_div (by positivity)).mpr hl
  obtain ⟨f,hf,hf'⟩ := exists_nat_pow_near hr hb'
  refine ⟨f,(le_div_iff₀' (by positivity)).mp hf,fun n hn => ?_⟩
  rw [div_lt_iff₀ (by positivity),pow_succ] at hf'
  have h₁ : L*√d ≤ 10*A*g*(g:ℝ)^f := by
    field_simp at hf'
    linarith
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have h₂ := pow_le_pow_left₀ (show 0 ≤ L*√d by positivity) h₁ 3
  have hp : (1:ℝ) ≤ p := by exact_mod_cast hg.mpos
  refine le_trans (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (fraction_pos hA hb).le (by positivity))) ?_
  refine le_trans ?_ (le_mul_of_one_le_left (size_pos (by omega) f).le hp)
  rw [fraction,vol,← pow_mul,Nat.mul_comm,pow_mul]
  rw [mul_pow,show (√d)^3 = d*√d by rw [pow_succ,Real.sq_sqrt hd.le],mul_pow (10*A*g)] at h₂
  field_simp
  linarith

end Bulk.Junction
