module

public import Bulk.LapScore
public import Bulk.LapOrder

/-! # Sorting length and winding before the limit of the interacting kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open BoseGas2D.Gas.LoopChain (boltz)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

lemma expand (hv : Measurable v) (L T : ℝ) (m j : ℕ) (b : ℕ → (Fin 3 → ℤ) → ℝ≥0∞)
    (π : Perm (Fin n)) (i : Fin n) :
    marked (planeLegs L j) (liftKernel L (1/T/(j+1))) b
      (legEnergy v L (1/T/(j+1)) m) (Fin n) i π =
      ∑' u, (∫⁻ w, links v L T m j π u w ∂Measure.pi fun _ => planeLegs L j) *
        b (orbit π i).card (vectorSum i π u) := by
  have hm (u : Fin n → Fin 3 → ℤ) : Measurable (links v L T m j π u) :=
    (measurable_prod_liftKernel L _ j n π u).mul
      (measurable_expPairSum hv L _ m j n)
  have he (w : Legs n j) :
      weightedLinks (liftKernel L (1/T/(j+1))) (b (orbit π i).card) i π w *
        boltz (legEnergy v L (1/T/(j+1)) m) w =
      ∑' u, links v L T m j π u w * b (orbit π i).card (vectorSum i π u) := by
    rw [weightedLinks,← ENNReal.tsum_mul_right]
    exact tsum_congr fun u => mul_right_comm _ _ _
  simp_rw [marked,weightedTrace,he]
  rw [lintegral_tsum (fun u => ((hm u).mul_const _).aemeasurable)]
  exact tsum_congr fun u => by rw [lintegral_mul_const _ (hm u)]

theorem score_le (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j : ℕ)
    {F : Obs (n+1)} (hF : UnitBound F) (b : ℕ → (Fin 3 → ℤ) → ℝ≥0∞)
    (hs : ∀ π u, ENNReal.ofReal (F π u) ≤ ∑ i, b (orbit π i).card (vectorSum i π u)) :
    ENNReal.ofReal (score L (gridKernel (energy v L m) (1 / T / (j + 1)) j) F) ≤
      ∑ k ∈ Finset.range (n+1), circle (planeLegs L j)
        (liftKernel L (1/T/(j+1))) (b (k+1)) (k+1) * torusPart v L T m j (n-k) := by
  let h := 1/T/((j:ℝ)+1)
  have hh : 0 < h := by unfold h; positivity
  have hh' := sort_marked (ν := planeLegs L j) (b := b)
    (measurable_liftKernel L h j) (measurable_legEnergy hv L h m j)
    (legEnergy_nonneg v L hh.le m) n
  have hpart (k : ℕ) :
      part (planeLegs L j) (fun x y => ∑' u, liftKernel L h u x y)
        (legEnergy v L h m) k = torusPart v L T m j k :=
    part_planeLegs_eq _ hv hL hh m j k
  simp_rw [hpart] at hh'
  rw [← grid_score hv hL hT m j hF]
  refine le_trans ?_ hh'
  refine mul_le_mul_right (Finset.sum_le_sum fun π _ => ?_) _
  unfold h
  simp_rw [expand hv]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (hs π u) _

end Bulk.Lap
