-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.SurviveDefs
public import Bulk.ArmExpansion
public import Bulk.SurviveIsPiece
import Bulk.SurviveSum

/-!
# Marked legs that survive against a frozen environment

At given anchors the density of the middle points is a mixture of pieces. In each piece the arms of
all legs outside a random set of marked legs are fixed, and the middle points of the legs in this set
have a product density with an exclusion.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace Bulk

open Bulk.Cubic (Vertex)

/-- **Survivors.** -/
theorem exists_survivor_pieces (pointwise : Bool) (ν B : ℝ) (hν : 0 < ν) (hB : 1 ≤ B) :
    ∃ lam : ℝ, 0 < lam ∧ lam = Survive.lowerConst B ∧ ∀ (M₁ K : ℕ) (q₁ q : ℝ),
      0 < q → (4 * q ≤ q₁ ∨ (q ≤ 1/128 ∧ (1/2:ℝ)^M₁ ≤ q₁)) →
      ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ (pointwise = true → η = armTolerance K q) ∧
      ∀ (v : Space → ℝ≥0∞) (N n m j' : ℕ) [NeZero N] (s h r₀ α : ℝ), IsRepulsive v →
        ArmScale pointwise v N s h r₀ B ε η m j' → 0 ≤ α → α ≤ 1 →
        ∃ (κ : Type) (_ : Fintype κ) (Θ : κ → Type) (_ : ∀ t, MeasurableSpace (Θ t))
          (μ : ∀ t, Measure (Θ t)) (_ : ∀ t, SigmaFinite (μ t))
          (P : ∀ t, ((Fin n → Space) × (Fin n → Space)) × Θ t → Piece (Fin n) N),
          (∀ t, Measurable fun x : (((Fin n → Space) × (Fin n → Space)) × Θ t) × (Fin n → Space) =>
            (P t x.1).density (N * s) r₀ x.2) ∧
          (∀ t F, MeasurableSet {x : (((Fin n → Space) × (Fin n → Space)) × Θ t) × (Fin n → Space) |
            (P t x.1).flag x.2 = F}) ∧
          (∀ t A b θ, IsPiece K M₁ s r₀ ν lam (fun i => squareOf s (A i)) (P t ((A, b), θ))) ∧
          (∀ A b y, cutDensity v (N * s) h m j' A b y =
            ∑ t, ∫⁻ θ, (P t ((A, b), θ)).density (N * s) r₀ y ∂μ t) ∧
          (∃ F : κ → Finset (Fin n), (∀ t A b θ, (P t ((A, b), θ)).free = F t) ∧
            ∀ A b y i, ∑ t, (if i ∈ F t then
                ∫⁻ θ, (P t ((A, b), θ)).density (N * s) r₀ y ∂μ t else 0) ≤
              ENNReal.ofReal α * cutDensity v (N * s) h m j' A b y) ∧
          ∀ A b (V : Finset (Vertex N)),
            ∑ t, ∫⁻ θ, ∑ F with V ⊆ F, (P t ((A, b), θ)).mass (N * s) r₀ F ∂μ t ≤
              armsMean v (N * s) h m j' A b fun P Q =>
                flagBound v N s h r₀ (ν / 2) α q₁ m K M₁ V P Q b := by
  refine ⟨Survive.lowerConst B, Survive.lowerConst_pos hB, rfl, fun M₁ K q₁ q hq hqK => ?_⟩
  obtain ⟨η, hη, heq, H⟩ := Survive.select pointwise K q hq
  refine ⟨1 / 10, η, by norm_num, hη, heq, fun v N n m j' _ s h r₀ α hv hs hα hα' => ?_⟩
  choose U hU using H v N n m j' s h r₀ B (1 / 10) hv hs
  let X : Survive.Par := ⟨v, N, s, h, r₀, ν, Survive.lowerConst B, α, m, K, M₁⟩
  haveI : NeZero X.N := inferInstanceAs (NeZero N)
  have hX : Survive.Scales X B j' := ⟨hB, hs.side, hs.step, hs.time_lower, hs.time_upper, rfl⟩
  have hvm : Measurable X.v := hv.measurable
  have hU' : ∀ G, Survive.IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (U G) := hU
  refine ⟨Survive.Index n, inferInstance,
    fun t => (t.1.2ᶜ : Finset (Fin n)) → (Fin j' → Space) × (Fin j' → Space), fun _ => inferInstance,
    fun _ => volume, fun _ => inferInstance,
    fun t x => Survive.piece X (U t.1.2) t.1.1 t.1.2 t.2.1 t.2.2 x.1.1 x.1.2 (Survive.outer t.1.2 x.2),
    fun t => ?_, fun t F => ?_, fun t A b θ => ?_, fun A b y => ?_, ?_, fun A b V => ?_⟩
  · exact Survive.measurable_density_data hvm (hU' t.1.2) t.1.1 t.2.1 t.2.2
  · exact Survive.measurableSet_flag_data hvm (U t.1.2) t.1.1 t.2.1 t.2.2 F
  · exact Survive.isPiece hX hvm (hU' t.1.2)
  · refine (Survive.cutDensity_eq hX hvm hα hα' hU' A b y).trans ?_
    exact (Survive.sum_index fun p S => ∫⁻ θ,
      (Survive.piece X (U p.2) p.1 p.2 S.1 S.2 A b (Survive.outer p.2 θ)).density X.L X.r₀ y).symm
  · refine ⟨fun t => t.1.2 \ (t.2.1.val ∪ t.2.2.val), fun _ _ _ _ => rfl, fun A b y i => ?_⟩
    refine le_trans (le_of_eq ?_) (Survive.cutDensity_free hX hvm hα hα' hU' A b y i)
    exact Survive.sum_index fun p S => if i ∈ p.2 \ (S.1 ∪ S.2) then
      ∫⁻ θ, (Survive.piece X (U p.2) p.1 p.2 S.1 S.2 A b (Survive.outer p.2 θ)).density X.L X.r₀ y
      else 0
  · refine le_trans (le_of_eq ?_) (Survive.sum_mass_le hX hvm hν.le hq.le hqK hU' A b V)
    rw [← Survive.sum_index fun p S => ∫⁻ θ, ∫⁻ y, Survive.flagged X (U p.2) V A b p.1 p.2 S.1 S.2 θ y]
    refine Finset.sum_congr rfl fun t _ => lintegral_congr fun θ => ?_
    rw [← Survive.sum_mass_piece hvm (hU' t.1.2)]

end Bulk
