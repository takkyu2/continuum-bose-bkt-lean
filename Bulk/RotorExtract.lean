-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Adapted for probabilities on winding sectors of linear distance.
module

public import Bulk.RotorPiece
public import Bulk.BatchMixture
public import Bulk.Extraction
public import Bulk.GridLower

/-! # Extract binomial shifts after summing over all spectators -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open Bulk.Cubic Batch

structure Bundle (v : Space → ℝ≥0∞) (k : ℕ) [NeZero k] (s h r₀ ν α q₁ p : ℝ) (m j' n M l K₁ M₁ : ℕ)
    (w : Finset (Vertex k) → (Fin (n + 1) → Space) → (Fin (n + 1) → Space) → ℝ≥0∞) : Prop where
  measurable : ∀ F, Measurable (Function.uncurry (w F))
  total : ∀ A b, ∑ F, w F A b = ∫⁻ y, cutDensity v (k * s) h m j' A b y
  variance : ∀ A b, ∀ (z : Space) (u : ℕ) (a : ℝ), Function.Injective (RelayShift.code z) → 1 ≤ u → 0 ≤ a →
    Tax z (u*l) (Orbit (k*s)) (cutDensity v (k*s) h m j' A b) (line z (k*s))
      (∑ F, w F A b * ENNReal.ofReal ((floorMass M u p a z F)^l))
  flags : ∀ A b (V : Finset (Vertex k)), ∑ F with V ⊆ F, w F A b ≤
    armsMean v (k * s) h m j' A b fun P Q => flagBound v k s h r₀ ν α q₁ m K₁ M₁ V P Q b

set_option maxHeartbeats 800000 in
theorem extract {v : Space → ℝ≥0∞} {N n m j' M M₁ l K : ℕ} [NeZero N]
    {s h r₀ α ν B q₁ q ε η p : ℝ} (hν : 0 < ν) (hB : 1 ≤ B) (hq : 0 < q) (hqq : 4*q ≤ q₁)
    (hv : IsRepulsive v) (hs : ArmScale false v N s h r₀ B ε η m j') (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hE : ∀ G : Finset (Fin (n+1)), ∃ U, Survive.IsExpansion v (N*s) h m s r₀ K q (j:=j') G U)
    (hl : 1 ≤ l) (H : Layer N K M M₁ s r₀ ν (Survive.lowerConst B) p) :
    ∃ w, Bundle v N s h r₀ (ν/2) α q₁ p m j' n M l K (M₁*l) w := by
  obtain ⟨κ, _, Θ, _, μ, _, P, hd, hF, hP, hcut, hflag⟩ :=
    pieces (M₁:=M₁*l) hν hB hq hqq hv hs hα hα' hE
  have hmass : ∀ t F, Measurable fun x => (P t x).mass (N * s) r₀ F := fun t F =>
    Extraction.measurable_mass (P t) _ _ (hd t) (hF t) F
  refine ⟨fun F A b => ∑ t, ∫⁻ θ, (P t ((A, b), θ)).mass (N * s) r₀ F ∂μ t, ?_⟩
  have hmeas : ∀ F, Measurable (Function.uncurry (fun A b => ∑ t, ∫⁻ θ, (P t ((A, b), θ)).mass (N * s) r₀ F ∂μ t)) := fun F =>
    Finset.measurable_fun_sum _ fun t _ => (hmass t F).lintegral_prod_right'
  suffices aux : ∀ A b : Fin (n+1) → Space,
      let w := fun F => ∑ t, ∫⁻ θ, (P t ((A,b),θ)).mass (N*s) r₀ F ∂μ t
      (∑ F, w F = ∫⁻ y, cutDensity v (N*s) h m j' A b y) ∧
      (∀ (z : Space) (u : ℕ) (a : ℝ), Function.Injective (RelayShift.code z) → 1 ≤ u → 0 ≤ a →
        Tax z (u*l) (Orbit (N*s)) (cutDensity v (N*s) h m j' A b) (line z (N*s))
          (∑ F, w F * ENNReal.ofReal ((floorMass M u p a z F)^l))) ∧
      ∀ V : Finset (Vertex N), ∑ F with V ⊆ F, w F ≤ armsMean v (N*s) h m j' A b fun a c =>
        flagBound v N s h r₀ (ν/2) α q₁ m K (M₁*l) V a c b from
    ⟨hmeas,fun A b => (aux A b).1,fun A b => (aux A b).2.1,fun A b => (aux A b).2.2⟩
  intro A b
  dsimp only
  -- the pieces at the given anchors
  have hD : ∀ t, Measurable (Function.uncurry fun θ y => (P t ((A, b), θ)).density (N * s) r₀ y) :=
    fun t => (hd t).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hm : ∀ t F, Measurable fun θ => (P t ((A, b), θ)).mass (N * s) r₀ F := fun t F =>
    (hmass t F).comp measurable_prodMk_left
  have hfl : ∀ t θ F, MeasurableSet {y | (P t ((A, b), θ)).flag y = F} := fun t θ F =>
    (hF t F).preimage measurable_prodMk_left
  have hc : cutDensity v (N * s) h m j' A b =
      fun y => ∑ t, ∫⁻ θ, (P t ((A, b), θ)).density (N * s) r₀ y ∂μ t := funext (hcut A b)
  rw [hc]

  refine ⟨Extraction.sum_mix_mass μ hD hm hfl, fun z u a hz hu ha f hf g hg hinv => ?_,fun V => ?_⟩
  · refine Extraction.mix_mean_le μ hD hm (fun F => ENNReal.ofReal ((floorMass M u p a z F)^l))
      (G:=fun y => ENNReal.ofReal (f (line z (N*s) y - g y)))
      (hf.meas.comp ((line_meas _ _).sub hg)).ennreal_ofReal ?_
    exact fun t θ => piece H hl ha hz hu (hP t A b θ) hf hg
      (fun y σ v => hinv y _ ⟨σ,v,rfl⟩)
  · refine le_trans (le_of_eq ?_) (hflag A b V)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => (lintegral_finsetSum _ fun F _ => hm t F).symm

def Available (v : Space → ℝ≥0∞) (ρ L T : ℝ) (m j n M b k₀ : ℕ)
    (pe q R D : ℝ) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (s : ℝ) (t j' : ℕ) (J r₀ ν q₁ : ℝ) (K₁ M₁ : ℕ),
    L = k*s ∧ k₀ ≤ k ∧ 1 ≤ s ∧ s ≤ D ∧ 1 ≤ t ∧ 1 / T * R ≤ t ∧ 0 < J ∧ J ≤ D*b ∧
    2 * (t * (j'+1)) ≤ j ∧ 1 / T / (j+1) * ((n:ℝ)+1)^2 * m ≤ 1/2 ∧
    ∃ (hj : 2 * (j'+1) ≤ j)
      (w : Finset (Vertex k) → (Fin (n+1) → Space) → (Fin (n+1) → Space) → ℝ≥0∞),
      Bundle v k s (1 / T / (j+1)) r₀ ν (J/(ρ*s^3)) q₁ pe m j' n M b K₁ M₁ w ∧
      ∀ V : Finset (Vertex k), gridMean v (k*s) T m (fun w : Legs (n+1) j =>
        flagBound v k s (1/T/(j+1)) r₀ ν (J/(ρ*s^3)) q₁ m K₁ M₁ V (fun i => firstArm hj (w i))
          (fun i => secondArm hj (w i)) fun i => secondAnchor hj (w i)) ≤ ENNReal.ofReal (q^V.card)

end Bulk.Roll
