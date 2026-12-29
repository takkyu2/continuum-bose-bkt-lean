-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Specialize to the uniform expansion and retain only the angular data.
module

public import Bulk.SurviveDefs
public import Bulk.ArmExpansion
public import Bulk.SurviveIsPiece
import Bulk.SurviveSum

/-! # Mixture from a specified positive expansion -/

public section
open MeasureTheory Set
open scoped ENNReal Nat
namespace Bulk.Batch
open Bulk.Cubic (Vertex)

theorem pieces {v : Space → ℝ≥0∞} {N n m j' M₁ K : ℕ} [NeZero N]
    {s h r₀ α ν B q₁ q ε η : ℝ} (hν : 0 < ν) (hB : 1 ≤ B) (hq : 0 < q) (hqq : 4*q ≤ q₁)
    (hv : IsRepulsive v) (hs : ArmScale false v N s h r₀ B ε η m j') (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hE : ∀ G : Finset (Fin n), ∃ U, Survive.IsExpansion v (N*s) h m s r₀ K q (j:=j') G U) :
        ∃ (κ : Type) (_ : Fintype κ) (Θ : κ → Type) (_ : ∀ t, MeasurableSpace (Θ t))
          (μ : ∀ t, Measure (Θ t)) (_ : ∀ t, SigmaFinite (μ t))
          (P : ∀ t, ((Fin n → Space) × (Fin n → Space)) × Θ t → Piece (Fin n) N),
          (∀ t, Measurable fun x : (((Fin n → Space) × (Fin n → Space)) × Θ t) × (Fin n → Space) =>
            (P t x.1).density (N * s) r₀ x.2) ∧
          (∀ t F, MeasurableSet {x : (((Fin n → Space) × (Fin n → Space)) × Θ t) × (Fin n → Space) |
            (P t x.1).flag x.2 = F}) ∧
          (∀ t A b θ, IsPiece K M₁ s r₀ ν (Survive.lowerConst B) (fun i => squareOf s (A i)) (P t ((A, b), θ))) ∧
          (∀ A b y, cutDensity v (N * s) h m j' A b y =
            ∑ t, ∫⁻ θ, (P t ((A, b), θ)).density (N * s) r₀ y ∂μ t) ∧
          ∀ A b (V : Finset (Vertex N)),
            ∑ t, ∫⁻ θ, ∑ F with V ⊆ F, (P t ((A, b), θ)).mass (N * s) r₀ F ∂μ t ≤
              armsMean v (N * s) h m j' A b fun P Q =>
                flagBound v N s h r₀ (ν / 2) α q₁ m K M₁ V P Q b := by
  choose U hU using hE
  let X : Survive.Par := ⟨v, N, s, h, r₀, ν, Survive.lowerConst B, α, m, K, M₁⟩
  have : NeZero X.N := inferInstanceAs (NeZero N)
  have hX : Survive.Scales X B j' := ⟨hB, hs.side, hs.step, hs.time_lower, hs.time_upper, rfl⟩
  have hvm : Measurable X.v := hv.measurable
  have hU' : ∀ G, Survive.IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (U G) := hU
  refine ⟨Survive.Index n, inferInstance,
    fun t => (t.1.2ᶜ : Finset (Fin n)) → (Fin j' → Space) × (Fin j' → Space), fun _ => inferInstance,
    fun _ => volume, fun _ => inferInstance,
    fun t x => Survive.piece X (U t.1.2) t.1.1 t.1.2 t.2.1 t.2.2 x.1.1 x.1.2 (Survive.outer t.1.2 x.2),
    fun t => ?_, fun t F => ?_, fun t A b θ => ?_, fun A b y => ?_, fun A b V => ?_⟩
  · exact Survive.measurable_density_data hvm (hU' t.1.2) t.1.1 t.2.1 t.2.2
  · exact Survive.measurableSet_flag_data hvm (U t.1.2) t.1.1 t.2.1 t.2.2 F
  · exact Survive.isPiece hX hvm (hU' t.1.2)
  · refine (Survive.cutDensity_eq hX hvm hα hα' hU' A b y).trans ?_
    exact (Survive.sum_index fun p S => ∫⁻ θ,
      (Survive.piece X (U p.2) p.1 p.2 S.1 S.2 A b (Survive.outer p.2 θ)).density X.L X.r₀ y).symm
  · refine le_trans (le_of_eq ?_) (Survive.sum_mass_le hX hvm hν.le hq.le (.inl hqq) hU' A b V)
    rw [← Survive.sum_index fun p S => ∫⁻ θ, ∫⁻ y, Survive.flagged X (U p.2) V A b p.1 p.2 S.1 S.2 θ y]
    refine Finset.sum_congr rfl fun t _ => lintegral_congr fun θ => ?_
    rw [← Survive.sum_mass_piece hvm (hU' t.1.2)]

end Bulk.Batch
