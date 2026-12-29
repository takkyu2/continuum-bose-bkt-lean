module

public import Bulk.AvenueCell

/-! # Separation including across the seam of the periodic box -/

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
variable {x' y' : ℝ}

lemma offset (hl : 0 < L) (hw : 5*B ≤ x') (hw' : x' ≤ L-5*B)
    (hy : 5*B ≤ y') (hy' : y' ≤ L-5*B) (hs : 10*B ≤ |x'-y'|) (a : ℤ) :
    10*B ≤ |x'-y'+L*a| := by
  rcases lt_trichotomy a 0 with h|h|h
  · have ht : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left ht hl.le,neg_le_abs (x'-y'+L*a)]
  · simpa [h] using hs
  have ht : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  linarith [mul_le_mul_of_nonneg_left ht hl.le,le_abs_self (x'-y'+L*a)]

lemma far (hb : 0 < B) (hl : 0 < L) (hs : 10*B*((g:ℝ)^f) ≤ L)
    (hz : z₁ ∈ region g f) (hw : z₂ ∈ region g f) (he : z₁ ≠ z₂) :
    10*B ≤ torusNorm L (center B z₁-center B z₂) := by
  obtain ⟨i,hi⟩ := different he
  have h : 10*B ≤ |center B z₁ i - center B z₂ i| := by
    change 10*B ≤ |(10 * (coord z₁ i:ℝ) + 5)*B - (10 * (coord z₂ i:ℝ) + 5)*B|
    rcases hi.lt_or_gt with h|h
    · have hh : (coord z₁ i:ℝ)+1 ≤ coord z₂ i := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right hh hb.le,neg_le_abs
        ((10 * (coord z₁ i:ℝ)+5)*B - (10 * (coord z₂ i:ℝ)+5)*B)]
    have hh : (coord z₂ i:ℝ)+1 ≤ coord z₁ i := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hh hb.le,le_abs_self
      ((10 * (coord z₁ i:ℝ)+5)*B - (10 * (coord z₂ i:ℝ)+5)*B)]
  obtain ⟨h₁,h₂⟩ := room hb hs hz i
  obtain ⟨h₃,h₄⟩ := room hb hs hw i
  refine le_ciInf fun u => le_trans ?_ (PiLp.norm_apply_le _ i)
  rw [Real.norm_eq_abs]
  exact offset hl h₁ h₂ h₃ h₄ h (u i)

end Bulk.Avenue
