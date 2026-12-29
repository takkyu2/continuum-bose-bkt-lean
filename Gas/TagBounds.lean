module

public import Gas.TagReverse
public import Gas.TagMax

/-! # Two-sided bounds for every length of the physical tagged cycle -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Tag
open Disk Limit
variable {ρ L T R : ℝ} {n k : ℕ}

def prob (ρ L T : ℝ) (n k : ℕ) : ℝ := tagMean ρ L T n (fun l => if l = k then 1 else 0)

def atLength (n k : ℕ) (π : Perm (Fin (n+1))) : ℝ :=
  if (orbit π 0).card = k then 1 else 0

theorem hit (n k : ℕ) (π : Perm (Fin (n+1))) : 0 ≤ atLength n k π := by
  unfold atLength
  split <;> norm_num

abbrev partition (ρ L T : ℝ) (n : ℕ) := (partitionFunction (disk ρ) L T n 0).re

def grid (ρ L T : ℝ) (j n : ℕ) : Kernel n :=
  gridKernel (energy (disk ρ) L 1) (1 / T / (j + 1)) j

theorem grid_tendsto (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    (F : Perm (Fin n) → ℝ) :
    Tendsto (fun j => mass L (grid ρ L T j n) F) atTop
      (𝓝 (mass L (planeKernel (disk ρ) L (1/T)) F)) := by
  have ht := one_div_pos.mpr hT
  refine tendsto_mass hL ht F (fun j => isDominated_gridKernel (measurable_disk ρ) L ht 1 j) ?_
  intro X Y
  rw [plane_eq hρ L ht]
  exact tendsto_gridKernel_energy (measurable_disk ρ) L ht 1 X Y

theorem grid_part_limit (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    Tendsto (fun j => mass L (grid ρ L T j n) (fun _ => 1)) atTop (𝓝 (partition ρ L T n)) := by
  rw [partition,partitionFunction_zero (measurable_disk ρ) hL hT,Complex.ofReal_re,← mass_one]
  exact grid_tendsto hρ hL hT _

theorem grid_hit (ρ : ℝ) (hT : 0 < T) (L : ℝ) (j : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n+1) :
    ((n+1 : ℕ) : ℝ≥0∞) * z (disk ρ) L T 1 j (atLength n k) =
      term ρ L T 1 j (n+1-k) k := by
  obtain _ | k := k
  · omega
  unfold atLength
  rw [sum_eq ρ L hT _ _ n (fun i => if i = k+1 then 1 else 0)]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · simp [Nat.add_sub_add_right]
  · intro i _ hn
    simp [hn]

theorem grid_part (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (j n : ℕ) :
    torusPart (disk ρ) L T 1 j n =
      ENNReal.ofReal (mass L (grid ρ L T j n) (fun _ => 1)) := by
  have h := z_const (measurable_disk ρ) hT L 1 1 j n
  rw [ENNReal.ofReal_one,one_mul] at h
  exact h.symm.trans (grid_mass (measurable_disk ρ) hL hT 1 j (fun _ => zero_le_one))

theorem prob_mul (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n k : ℕ) :
    prob ρ L T n k * partition ρ L T (n+1) =
      mass L (planeKernel (disk ρ) L (1/T)) (atLength n k) := by
  change boseMean ρ L T (n+1) (fun π _ => atLength n k π) * _ = _
  rw [mean_eq,partition,div_mul_cancel₀ _ (partition_pos hρ hL hT _).ne']

theorem between (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T)
    (hk : 1 ≤ k) (hkn : k ≤ n+1) (hn : ((n+1 : ℕ) : ℝ) ≤ R * ρ * L ^ 2) :
    L^2 * cycleBase ρ T R k * partition ρ L T (n+1-k) ≤
        ((n+1 : ℕ) : ℝ) * (prob ρ L T n k * partition ρ L T (n+1)) ∧
      ((n+1 : ℕ) : ℝ) * (prob ρ L T n k * partition ρ L T (n+1)) ≤
        L^2 * (4 * (T+1)) * partition ρ L T (n+1-k) := by
  have hL0 := one_pos.trans_le hL
  rw [prob_mul hρ hL0 hT]
  have hr (j : ℕ) := grid_mass (measurable_disk ρ) hL0 hT 1 j (hit n k)
  have hm (j a : ℕ) (F : Perm (Fin a) → ℝ) (hf : ∀ π, 0 ≤ F π) :
      0 ≤ mass L (grid ρ L T j a) F :=
    mass_nonneg (isDominated_gridKernel (measurable_disk ρ) L (one_div_pos.mpr hT) 1 j) hf
  have hp := grid_part_limit hρ hL0 hT (n+1-k)
  have hq := (grid_tendsto hρ hL0 hT (atLength n k)).const_mul ((n+1 : ℕ) : ℝ)
  have hc := cycleBase_pos (ρ := ρ) (R := R) hT hk
  have hw (j : ℕ) : ENNReal.ofReal (((n+1 : ℕ) : ℝ) *
        mass L (grid ρ L T j (n+1)) (atLength n k)) = term ρ L T 1 j (n+1-k) k := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact (congrArg (((n+1 : ℕ) : ℝ≥0∞) * ·) (hr j).symm).trans (grid_hit ρ hT L j hk hkn)
  constructor
  · refine le_of_tendsto_of_tendsto' (hp.const_mul _) hq fun j => ?_
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Nat.cast_nonneg _) (hm j _ _ (hit n k)))).mp
    rw [hw,ENNReal.ofReal_mul (by positivity),← grid_part ρ hL0 hT]
    exact grid_cycle_base (one_pos.trans_le hρ) hL0 hT _ _ _ _ hk
      ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn)
  · refine le_of_tendsto_of_tendsto' hq (hp.const_mul _) fun j => ?_
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (hm j _ _ (fun _ => zero_le_one)))).mp
    rw [hw,ENNReal.ofReal_mul (by positivity),← grid_part ρ hL0 hT]
    exact upper ρ hL hT _ _ _ hk

end BoseGas2D.Gas.Tag
