-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three dimensions and nonradial potentials with a quantitative guard.
module

public import Bulk.ActivityLegs

public import Bulk.SurviveDefs
import BoseGas2D.Gas.Expansion
import Bulk.ArmExpansionTools
import Bulk.ArmExpansionMean

/-!
# An integrated expansion for the arms of one side

The arms of the legs in a set `G` interact with fixed arms of the other legs and among each other. The
integral over these arms is the product of the kernels of the single arms times a sum of nonnegative
weights over subsets `S` of `G`. The weight of `S` depends on the end points of the arms in `S` only.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

open BoseGas2D.Gas

namespace Bulk

open ArmExpansion

open Classical in
/-- **Expansion with an integrated majorant.** The arms go from `a i` to `z i`, `i ∈ G`, the fixed arms are `c i`, `i ∉ G`. -/
theorem integrated_arm_expansion (K : ℕ) (q₁ : ℝ) (hq₁ : 0 < q₁)
    {v : Space → ℝ≥0∞} {N n m j' : ℕ} {s h r₀ B ε η : ℝ} (hv : IsRepulsive v)
    (hS : ArmScale false v N s h r₀ B ε η m j')
    (hc : Activity.ArmBound (N*s) hv.measurable hS.step.le m s r₀ j' K (min q₁ 1 / 3))
    (G : Finset (Fin n)) :
      ∃ U : Finset (Fin n) → (Fin n → Fin (j' + 1) → Space) → (Fin n → Space) → (Fin n → Space) → ℝ≥0∞,
        (∀ S, Measurable fun x : (Fin n → Fin (j' + 1) → Space) × (Fin n → Space) × (Fin n → Space) =>
          U S x.1 x.2.1 x.2.2) ∧
        (∀ S c c' a a' z z', (∀ i ∉ G, c i = c' i) → (∀ i ∈ S, a i = a' i ∧ z i = z' i) →
          U S c a z = U S c' a' z') ∧
        ∀ c a z,
          (∀ i ∈ G, ‖z i - a i‖ ≤ 6 * s ∧ ENNReal.ofReal (heat ((j' + 1) * h) (z i - a i) / 2) ≤
            armKernel v (N * s) h m s Gᶜ c (a i) (z i)) →
          (∀ i ∈ G, ∀ i' ∈ G, i ≠ i' →
            r₀ < torusNorm (N * s) (a i - a i') ∧ r₀ < torusNorm (N * s) (z i - z i')) →
          ((∀ i ∈ G, (G.filter fun i' => torusNorm (N * s) (a i - a i') ≤ 50 * s).card ≤ K) ∨
            ∀ i ∈ G, (G.filter fun i' => torusNorm (N * s) (z i - z i') ≤ 50 * s).card ≤ K) →
          (∫⁻ w : G → Fin (j' + 1) → Space, (∏ i, legKernel (heat h) (w i) (fun _ => z i) *
              if Confined (10 * s) (w i) then
                ∏ i' ∈ Gᶜ, ENNReal.ofReal (Real.exp (-legEnergy v (N * s) h m (w i) (c i'))) else 0) *
              ENNReal.ofReal (Real.exp (-pairSum (legEnergy v (N * s) h m) w))
                ∂Measure.pi fun i : G => startLegs (a i) j') =
            (∏ i ∈ G, armKernel v (N * s) h m s Gᶜ c (a i) (z i)) * ∑ S ∈ G.powerset, U S c a z ∧
          ∀ D ⊆ G, ∑ S ∈ G.powerset with D ⊆ S, U S c a z ≤
            ENNReal.ofReal (q₁ ^ D.card) * ∑ S ∈ G.powerset, U S c a z := by
  set q := min q₁ 1 / 3
  have hq : 0 < q := by unfold q;positivity
  have hq3 : q ≤ 1/2 := by unfold q;linarith [min_le_right q₁ 1]
  have hq1 : 3*q ≤ q₁ := by unfold q;linarith [min_le_left q₁ 1]
  have hvm := hv.measurable
  have hh := hS.step
  refine ⟨fun S c a z => armWeight v (N * s) h m s q G S c a z,
    fun S => measurable_armWeight hvm (N * s) hh.le m s q G S,
    fun S c c' a a' z z' hc haz => armWeight_congr v (N * s) h m s q G S hc haz, ?_⟩
  intro c a z hgood hsep hdeg
  have h0 : ∀ i : G, armKernel v (N * s) h m s Gᶜ c (a i) (z i) ≠ 0 := fun i =>
    armKernel_ne_zero hh (hgood i i.2).2
  have hdegree : ∀ x : G, (nearGraph (N * s) (21 * s) fun i : G => a i).degree x ≤ K :=
    fun x => degree_le hS.side (fun i hi => (hgood i hi).1) hdeg x
  obtain ⟨W,hW0⟩ := hc G c a z hgood hsep hdegree
  obtain ⟨hpos, hid, hincl⟩ := hW0.expansion hq3
  simp only [Activity.legs] at hpos hid hincl
  have hW : ∀ S' : Finset G, 0 ≤ rawWeight v (N * s) h m s q G S' c a z := fun S' =>
    mul_nonneg (mul_nonneg (pow_nonneg hq.le _) (pow_nonneg (by linarith) _)) (hpos S').le
  have hU : ∀ S, armWeight v (N * s) h m s q G S c a z =
      ENNReal.ofReal (rawWeight v (N * s) h m s q G (S.subtype (· ∈ G)) c a z) := fun S =>
    armWeight_eq hvm (N * s) h m s q G S c a z
  have htot : ∑ S ∈ G.powerset, armWeight v (N * s) h m s q G S c a z =
      ENNReal.ofReal (∑ S' : Finset G, rawWeight v (N * s) h m s q G S' c a z) := by
    simp_rw [hU]
    rw [sum_powerset_subtype_univ G fun S' => ENNReal.ofReal (rawWeight v (N * s) h m s q G S' c a z),
      ENNReal.ofReal_sum_of_nonneg fun S' _ => hW S']
  refine ⟨?_, fun D hD => ?_⟩
  · have h1 := lintegral_arms_eq hvm hS h0
    erw [hid] at h1
    rw [htot, ← Finset.prod_coe_sort]
    exact h1
  · have h3 : ∑ S ∈ G.powerset with D ⊆ S, armWeight v (N * s) h m s q G S c a z =
        ENNReal.ofReal (∑ S' : Finset G with D.subtype (· ∈ G) ⊆ S',
          rawWeight v (N * s) h m s q G S' c a z) := by
      simp_rw [hU]
      rw [sum_powerset_subtype hD fun S' => ENNReal.ofReal (rawWeight v (N * s) h m s q G S' c a z),
        ENNReal.ofReal_sum_of_nonneg fun S' _ => hW S']
    have hcard : (D.subtype (· ∈ G)).card = D.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi => hD hi]
    have h4 := hincl (D.subtype (· ∈ G))
    rw [hid, hcard] at h4
    rw [h3, htot, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h4.trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq1 _)
      (Finset.sum_nonneg fun S' _ => hW S')

end Bulk
