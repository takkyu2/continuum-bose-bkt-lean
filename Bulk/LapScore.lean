module

public import Bulk.TagTransfer
public import Bulk.WindPoint
public import Bulk.Unfold

/-! # Retaining the marks on both the permutation and the integer lifts at the mesh limit -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv Filter Topology
open scoped ENNReal Nat

namespace Bulk.Lap

open Limit Cut Tag
open BoseGas2D.Gas (pairSum orbit)

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

abbrev Obs (n : ℕ) := Perm (Fin n) → (Fin n → Fin 3 → ℤ) → ℝ

def UnitBound (F : Obs n) := ∀ π u, 0 ≤ F π u ∧ F π u ≤ 1

lemma UnitBound.allowed {F : Obs n} (h : UnitBound F) (π : Perm (Fin n)) : IsWeight (F π) :=
  ⟨1,zero_le_one,fun u => by
    rw [one_mul,abs_of_nonneg (h π u).1]
    exact (h π u).2.trans (one_le_windFactor _)⟩

def score (L : ℝ) (K : Kernel n) (F : Obs n) : ℝ :=
  (n ! : ℝ)⁻¹ * ∑ π, ∑' u, F π u * shiftTrace (cellVol L n) (fun X => X) (fun X => X ∘ π) L K u

lemma score_mean (v : Space → ℝ≥0∞) (L T : ℝ) (F : Obs n) :
    boseMean v L T n F = score L (planeKernel v L (1/T)) F /
      (partitionFunction v L T n 0).re := rfl

lemma tendsto_score (hL : 0 < L) {t : ℝ} (ht : 0 < t) {F : Obs n} (hF : UnitBound F)
    {K : ℕ → Kernel n} {Y : Kernel n}
    (hK : ∀ j, IsDominated t (K j)) (hc : ∀ X Y', Tendsto (fun j => K j X Y') atTop (𝓝 (Y X Y'))) :
    Tendsto (fun j => score L (K j) F) atTop (𝓝 (score L Y F)) := by
  have := isFiniteMeasure_cellVol hL n
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun π _ => ?_)
  exact (isFrame_closed hL n π).tendsto_tsum hL ht (hF.allowed π) hK hc

def links (v : Space → ℝ≥0∞) (L T : ℝ) (m j : ℕ) (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) (w : Legs n j) :=
  (∏ i, liftKernel L (1/T/(j+1)) (u i) (w i) (w (π i))) *
  ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L (1/T/(j+1)) m) w))

lemma grid_score (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j : ℕ) {F : Obs n} (hF : UnitBound F) :
    (n ! : ℝ≥0∞)⁻¹ * ∑ π, ∑' u,
      (∫⁻ w, links v L T m j π u w ∂Measure.pi fun _ => planeLegs L j) * ENNReal.ofReal (F π u) =
      ENNReal.ofReal (score L (gridKernel (energy v L m) (1 / T / (j + 1)) j) F) := by
  have ht := one_div_pos.mpr hT
  have := isFiniteMeasure_cellVol hL n
  have hK := isDominated_gridKernel (ι := Fin n) hv L ht m j
  rw [score,← inv_factorial_mul_ofReal,ENNReal.ofReal_sum_of_nonneg]
  swap
  · intro π _
    exact tsum_nonneg fun u => mul_nonneg (hF π u).1 (shiftTrace_nonneg hK u)
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← (isFrame_closed hL n π).tsum_lintegral hK hL ht (hF.allowed π) (fun u => (hF π u).1)]
  exact tsum_congr fun u => congrArg (· * _) (lintegral_gridKernel_eq hv hL (by positivity) m j n π u).symm

end Bulk.Lap
