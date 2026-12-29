module

public import Gas.TagBounds
public import Gas.WindPoint
import BoseGas2D.Gas.Unfold

/-! # Retaining the marks on both the permutation and the integer lifts at the mesh limit -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Record

open Disk Limit Cut Tag

variable {ρ L T : ℝ} {n : ℕ}

abbrev Obs (n : ℕ) := Perm (Fin n) → (Fin n → Fin 2 → ℤ) → ℝ

def UnitBound (F : Obs n) := ∀ π u, 0 ≤ F π u ∧ F π u ≤ 1

lemma UnitBound.allowed {F : Obs n} (h : UnitBound F) (π : Perm (Fin n)) : IsWeight (F π) :=
  ⟨1,zero_le_one,fun u => by
    rw [one_mul,abs_of_nonneg (h π u).1]
    exact (h π u).2.trans (one_le_windFactor _)⟩

def score (L : ℝ) (K : Kernel n) (F : Obs n) : ℝ :=
  (n ! : ℝ)⁻¹ * ∑ π, ∑' u, F π u * shiftTrace (cellVol L n) (fun X => X) (fun X => X ∘ π) L K u

lemma score_mean (ρ L T : ℝ) (F : Obs n) :
    boseMean ρ L T n F = score L (planeKernel (disk ρ) L (1/T)) F /
      (partitionFunction (disk ρ) L T n 0).re := rfl

lemma tendsto_score (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) {F : Obs n} (hF : UnitBound F) :
    Tendsto (fun j => score L (grid ρ L T j n) F) atTop
      (𝓝 (score L (planeKernel (disk ρ) L (1/T)) F)) := by
  have ht := one_div_pos.mpr hT
  have := isFiniteMeasure_cellVol hL n
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun π _ => ?_)
  refine (isFrame_closed hL n π).tendsto_tsum hL ht (hF.allowed π)
    (fun j => isDominated_gridKernel (measurable_disk ρ) L ht 1 j) ?_
  intro X Y
  rw [plane_eq hρ L ht]
  exact tendsto_gridKernel_energy (measurable_disk ρ) L ht 1 X Y

def links (ρ L T : ℝ) (j : ℕ) (π : Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) (w : Legs n j) :=
  (∏ i, liftKernel L (1/T/(j+1)) (u i) (w i) (w (π i))) *
  ENNReal.ofReal (Real.exp (-pairSum (legEnergy (disk ρ) L (1/T/(j+1)) 1) w))

lemma grid_score (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (j : ℕ) {F : Obs n} (hF : UnitBound F) :
    (n ! : ℝ≥0∞)⁻¹ * ∑ π, ∑' u,
      (∫⁻ w, links ρ L T j π u w ∂Measure.pi fun _ => planeLegs L j) * ENNReal.ofReal (F π u) =
      ENNReal.ofReal (score L (grid ρ L T j n) F) := by
  have ht := one_div_pos.mpr hT
  have := isFiniteMeasure_cellVol hL n
  have hv := measurable_disk ρ
  have hK := isDominated_gridKernel (ι := Fin n) hv L ht 1 j
  rw [score,grid,← inv_factorial_mul_ofReal,ENNReal.ofReal_sum_of_nonneg]
  swap
  · intro π _
    exact tsum_nonneg fun u => mul_nonneg (hF π u).1 (shiftTrace_nonneg hK u)
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← (isFrame_closed hL n π).tsum_lintegral hK hL ht (hF.allowed π) (fun u => (hF π u).1)]
  exact tsum_congr fun u => congrArg (· * _) (lintegral_gridKernel_eq hv hL (by positivity) 1 j n π u).symm

end BoseGas2D.Gas.Record
