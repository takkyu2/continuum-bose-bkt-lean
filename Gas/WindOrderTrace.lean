module

public import Gas.WindOrder
public import BoseGas2D.Gas.Unfold

/-! # Turning the marked loop sum into a trace estimate for the physical gas -/

public section
open MeasureTheory Equiv Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Record

open LoopChain Disk Limit Tag

variable {ρ L T : ℝ} {n : ℕ}

lemma expand (ρ L T : ℝ) (j : ℕ) (f : ℕ → ℝ≥0∞) (b : (Fin 2 → ℤ) → ℝ)
    (π : Perm (Fin n)) (i : Fin n) :
    marked (planeLegs L j) (liftKernel L (1/T/(j+1))) b
      (legEnergy (disk ρ) L (1/T/(j+1)) 1) f (Fin n) i π =
      ∑' u, (∫⁻ w, links ρ L T j π u w ∂Measure.pi fun _ => planeLegs L j) *
        (f (orbit π i).card * ENNReal.ofReal (loopWind b i π u ^ 2)) := by
  have hm (u : Fin n → Fin 2 → ℤ) : Measurable (links ρ L T j π u) :=
    (measurable_prod_liftKernel L _ j n π u).mul
      (measurable_expPairSum (measurable_disk ρ) L _ 1 j n)
  have he (w : Legs n j) :
      windLinks (liftKernel L (1/T/(j+1))) b i π w *
        boltz (legEnergy (disk ρ) L (1/T/(j+1)) 1) w =
      ∑' u, links ρ L T j π u w * ENNReal.ofReal (loopWind b i π u ^ 2) := by
    rw [windLinks,← ENNReal.tsum_mul_right]
    exact tsum_congr fun u => mul_right_comm _ _ _
  simp_rw [marked,windWeight,he]
  rw [lintegral_tsum (fun u => ((hm u).mul_const _).aemeasurable),← ENNReal.tsum_mul_left]
  exact tsum_congr fun u => by rw [lintegral_mul_const _ (hm u),mul_left_comm]

theorem score_le (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (j : ℕ)
    {F : Obs (n+1)} (hF : UnitBound F) (f : ℕ → ℝ≥0∞) (b : (Fin 2 → ℤ) → ℝ)
    (hs : ∀ π u, ENNReal.ofReal (F π u) ≤ ∑ i, f (orbit π i).card *
        ENNReal.ofReal (loopWind b i π u ^ 2)) :
    ENNReal.ofReal (score L (grid ρ L T j (n+1)) F) ≤
      ∑ k ∈ Finset.range (n+1), f (k+1) * (loopSecond (planeLegs L j)
        (liftKernel L (1/T/(j+1))) b (k+1) * torusPart (disk ρ) L T 1 j (n-k)) := by
  let h := 1/T/((j:ℝ)+1)
  have hh : 0 < h := by unfold h; positivity
  have hv := measurable_disk ρ
  have hh' := sort_marked (ν := planeLegs L j) (b := b)
    (measurable_liftKernel L h j) (measurable_legEnergy hv L h 1 j)
    (legEnergy_nonneg (disk ρ) L hh.le 1) f n
  have hpart (k : ℕ) :
      part (planeLegs L j) (fun x y => ∑' u, liftKernel L h u x y)
        (legEnergy (disk ρ) L h 1) k = torusPart (disk ρ) L T 1 j k :=
    part_planeLegs_eq _ hv hL hh 1 j k
  simp_rw [hpart] at hh'
  rw [← grid_score ρ hL hT j hF]
  refine le_trans ?_ hh'
  refine mul_le_mul_right (Finset.sum_le_sum fun π _ => ?_) _
  unfold h
  simp_rw [expand]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (hs π u) _

end BoseGas2D.Gas.Record
