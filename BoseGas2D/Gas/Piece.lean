-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Gas.PieceDefs
public import BoseGas2D.Gas.PieceBoundsSum
import BoseGas2D.Gas.PieceBoundsData
import BoseGas2D.Gas.PieceBoundsMask
import BoseGas2D.Gas.PieceBoundsOverlap
import BoseGas2D.Gas.PieceBoundsVariance

/-!
# The choice lemma for a piece

The fluctuations and the overlaps of a piece are bounded from below by the worst mean values at the
flags of the piece.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

open Planar (Edge Dir Mask Vertex condVariance currentAffinity)

/-- **The choice lemma for a piece.** -/
theorem exists_piece_bounds (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (r : ℝ) (hr₀ : 0 < r) (htr : (r/3)^M ≤ p/3) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ lam : ℝ, 0 < lam → ∃ M₁ : ℕ, 1 ≤ M₁ ∧ M₁ = Choice.trials r lam * M ∧ ∀ K : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (N n : ℕ) [NeZero N] (s r₀ : ℝ), 4 ≤ N → 0 < s → 0 < r₀ → r₀ ≤ ε * s →
        -- the prediction loss that remains when the unlabelled positions are known
        (∀ (a : Fin n → Fin 2 → ℤ) (P : Piece (Fin n) N), IsPiece K M₁ s r₀ ν lam a P →
          ∀ (obs : Test M) (g : (Fin n → Plane) → ℝ), Measurable g → (∀ y (σ : Equiv.Perm (Fin n))
            (u : Fin n → Fin 2 → ℤ), g (fun i => y (σ i) + period (N * s) (u i)) = g y) →
              ∑ F, P.mass (N * s) r₀ F * ENNReal.ofReal (worstMean p F obs.budget) ≤
                ∫⁻ y, P.density (N * s) r₀ y *
                  ENNReal.ofReal (obs.pay (obs.score N s (N * s) a y - g y))) ∧
        -- the overlap of the unlabelled densities after moving one point by `z`
        ∀ (a : Fin (n + 1) → Fin 2 → ℤ) (P : Piece (Fin (n + 1)) N),
          IsPiece K M₁ s r₀ ν lam a P → ∀ (b b' : Vertex N) (z : Plane),
            ENNReal.ofReal (s ^ 2 / 4) ≤ volume {x | x ∈ cell (N * s) ∧
              boxOf (N * s) N x = vertexBox b ∧ boxOf (N * s) N (x + z) = vertexBox b'} →
            ENNReal.ofReal (1 / 32) * (n ! * ∑ F, P.mass (N * s) r₀ F * ENNReal.ofReal
                (worstMean p F (fun m => openScore M m b b'))) ≤
              ∫⁻ x in {x | x ∈ cell (N * s) ∧ boxOf (N * s) N x = vertexBox b ∧
                  boxOf (N * s) N (x + z) = vertexBox b'},
                ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell (N * s)},
                  (PieceBounds.rooted P.free (N * s) (P.density (N * s) r₀) (Fin.cons x Y : Fin (n + 1) → Plane) *
                    PieceBounds.rooted P.free (N * s) (P.density (N * s) r₀)
                      (Fin.cons (x + z) Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ) := by
  obtain ⟨ν, hν, hc⟩ := exists_choice_mask M hM p hp hp1 r hr₀ htr
  refine ⟨ν, hν, fun lam hlam => ?_⟩
  obtain ⟨M₁, hM₁, heq, hc⟩ := hc lam hlam
  refine ⟨M₁, hM₁, heq, fun K => ?_⟩
  obtain ⟨ε, hε, hc⟩ := hc K
  refine ⟨ε, hε, fun N n _ s r₀ hN hs hr₀ hr =>
    ⟨fun a P hP obs g hg hgi => ?_, fun a P hP b b' z hz => ?_⟩⟩
  · by_cases hf : P.free.Nonempty
    · obtain ⟨m, t, e, hsp⟩ := PieceBounds.exists_isSplit P hf
      refine hsp.variance obs hP _ _ p obs.pos (fun η hη => ?_) hg hgi
      refine hsp.exists_flagLaw hP hM₁ (A := fun h a' μ => ∀ g : (Fin (m + 1) → Plane) → ℝ,
        Measurable g → (∀ y (σ : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1) → Fin 2 → ℤ),
          g (fun i => y (σ i) + period (N * s) (u i)) = g y) →
            ENNReal.ofReal (∫ k, obs.budget k ∂μ) * ∫⁻ y, exclusionDensity (N * s) r₀ h y ≤
              ∫⁻ y, exclusionDensity (N * s) r₀ h y *
                ENNReal.ofReal (obs.pay (obs.score N s (N * s) a' y - g y))) (fun h a' J hJ => ?_) hη
      obtain ⟨μ, h1, h2, h3, _⟩ := hc N m s r₀ h a' J hN hs hr₀ hr hJ
      exact ⟨μ, h1, h2, h3 obs⟩
    · rw [PieceBounds.sum_mass_eq_zero hP hM₁ hf _ _ p obs.pos
        obs.erased]
      exact zero_le
  · by_cases hf : P.free.Nonempty
    · obtain ⟨m, t, e, hsp⟩ := PieceBounds.exists_isSplit P hf
      have hL : 0 < (N : ℝ) * s := mul_pos (Nat.cast_pos.2 (by omega)) hs
      refine hsp.overlap hP hL _ p (PieceBounds.overlap_nonneg M b b') _ z fun η hη => ?_
      refine hsp.exists_flagLaw hP hM₁ (A := fun h _ μ =>
        ENNReal.ofReal ((∫ k, openScore M k b b' ∂μ) / 32) *
          (m ! * ∫⁻ y, exclusionDensity (N * s) r₀ h y) ≤
            ∫⁻ x in {x | x ∈ cell (N * s) ∧ boxOf (N * s) N x = vertexBox b ∧
                boxOf (N * s) N (x + z) = vertexBox b'},
              ∫⁻ Q in {Q : Fin m → Plane | ∀ i, Q i ∈ cell (N * s)},
                (foldedDensity (N * s) r₀ h (Fin.cons x Q : Fin (m + 1) → Plane) *
                  foldedDensity (N * s) r₀ h (Fin.cons (x + z) Q : Fin (m + 1) → Plane)) ^
                    (1 / 2 : ℝ)) (fun h a' J hJ => ?_) hη
      obtain ⟨μ, h1, h2, _, h3⟩ := hc N m s r₀ h a' J hN hs hr₀ hr hJ
      refine ⟨μ, h1, h2, ?_⟩
      exact h3 b b' z hz
    · rw [PieceBounds.sum_mass_eq_zero hP hM₁ hf _ _ p (PieceBounds.overlap_nonneg M b b')
        (PieceBounds.overlap_erased M b b'), mul_zero, mul_zero]
      exact zero_le

end BoseGas2D.Gas
