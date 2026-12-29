-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Gas.FlagMix
public import Gas.StockAffinity

/-!
# The worst mean values and single laws of masks

The worst mean value of a nonnegative function is at most the mean value in each admitted law. If
all vertices are flagged, the mask with all edges erased is admitted, and the three functions of
Proposition 6.1 vanish there.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.PieceBounds

open Planar (Edge Dir Mask Vertex condVariance currentAffinity divergence current currentTransport
  Coins)

variable {N : ℕ}

theorem worstMean_le {p : ℝ} {F : Finset (Vertex N)} {f : Mask N → ℝ} (hf : ∀ m, 0 ≤ f m)
    {μ : Measure (Mask N)} (hμ : IsFlagLaw p F μ) : worstMean p F f ≤ ∫ m, f m ∂μ :=
  csInf_le ⟨0, by rintro x ⟨μ', _, rfl⟩; exact integral_nonneg hf⟩ ⟨μ, hμ, rfl⟩

/-- The mask with all edges erased is admitted if all vertices are flagged. -/
theorem isFlagLaw_univ [NeZero N] (p : ℝ) :
    IsFlagLaw p (Finset.univ : Finset (Vertex N)) (Measure.dirac fun _ => true) where
  prob := inferInstance
  sparse S hS := by
    have h : S = ∅ := Finset.eq_empty_of_forall_notMem fun e he => hS e he (Finset.mem_univ _)
    subst h
    simp

theorem worstMean_univ_le [NeZero N] (p : ℝ) {f : Mask N → ℝ} (hf : ∀ m, 0 ≤ f m)
    (h0 : f (fun _ => true) = 0) : worstMean p Finset.univ f ≤ 0 := by
  refine (worstMean_le hf (isFlagLaw_univ p)).trans ?_
  rw [integral_dirac, h0]

/-! ### The three functions are nonnegative -/

theorem coinMean_nonneg {M : ℕ} [NeZero N] {f : Coins N M → ℝ} (hf : ∀ l, 0 ≤ f l) :
    0 ≤ Planar.coinMean f :=
  div_nonneg (Finset.sum_nonneg fun l _ => hf l) (Nat.cast_nonneg _)

theorem condVariance_nonneg [NeZero N] (M : ℕ) (m : Mask N) : 0 ≤ condVariance M m :=
  coinMean_nonneg fun _ => sq_nonneg _

/-! ### All edges erased -/

theorem current_erased [NeZero N] {M : ℕ} (l : Coins N M) :
    current (fun _ => true) l = 0 := by
  funext e
  simp [current]

theorem divergence_zero [NeZero N] : divergence (0 : Edge N → ℤ) = 0 := by
  funext x
  simp [divergence]

theorem condVariance_erased [NeZero N] (M : ℕ) :
    condVariance M (fun _ : Edge N => true) = 0 := by
  simp [condVariance, current_erased, Planar.coinMean, currentTransport]

theorem overlap_nonneg [NeZero N] (M : ℕ) (b b' : Vertex N) (m : Mask N) :
    0 ≤ openScore M m b b' := openScore_nonneg _ _ _ _

theorem overlap_erased [NeZero N] (M : ℕ) (b b' : Vertex N) :
    openScore M (fun _ => true) b b' = 0 := by simp [openScore]

end BoseGas2D.Gas.PieceBounds
