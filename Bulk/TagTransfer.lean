module

public import Bulk.TagGrid
public import Bulk.Ideal
import Bulk.LegsBasic
import BoseGas2D.Gas.LoopGasSplit

/-! # Unnormalized cycle sums and normalized tags -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv Filter Topology
open scoped ENNReal Nat

open BoseGas2D.Gas (links part pairSum)
open BoseGas2D.Gas (measurable_links measurable_pairSum)
open BoseGas2D.Gas (orbit)
open BoseGas2D.Gas.Tag (sector sorted sector_map relabel mem size)
namespace Bulk.Tag
open Limit BoseGas2D.Gas.Disk

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

def z (v : Space → ℝ≥0∞) (L T : ℝ) (m j : ℕ) (F : Perm (Fin n) → ℝ) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π, ENNReal.ofReal (F π) *
    sector (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1))))
      (legEnergy v L (1 / T / (j + 1)) m) π

theorem z_const (hv : Measurable v) (hT : 0 < T) (L c : ℝ) (m j n : ℕ) :
    z v L T m j (n := n) (fun _ => c) = ENNReal.ofReal c * torusPart v L T m j n := by
  let h := 1 / T / (j + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hM := measurable_legKernel (measurable_periodicHeat L hh.le) j
  have hE := measurable_legEnergy hv L h m j
  rw [z,← Finset.mul_sum,mul_left_comm]
  unfold torusPart part sector
  simp_rw [Finset.sum_mul]
  congr 2
  exact (lintegral_finsetSum _ fun π _ => (measurable_links hM π).mul
    ((measurable_pairSum hE).neg.exp.ennreal_ofReal)).symm

theorem partition_pos (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    0 < (partitionFunction v L T n 0).re := by
  let ρ := ((n:ℝ)+1)/L^3
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hn : (n:ℝ) ≤ 1 * ρ * L^3 := by
    rw [one_mul, show ρ * L^3 = (n:ℝ)+1 from div_mul_cancel₀ _ (by positivity)]
    linarith
  let a := insertionCost v ρ T 1 ^ n
  have ha : 0 < a := pow_pos (cost_pos hρ hT one_pos) _
  have ht := one_div_pos.mpr hT
  rw [partitionFunction_zero hv.measurable hL hT,Complex.ofReal_re,← mass_one]
  refine (one_div_pos.mpr ha).trans_le (sub_nonneg.mp (nonneg_of_grid hv.measurable L ht
    (F := fun K => mass L (n := n) K (fun _ => 1) - 1/a)
    (fun _ _ hK hl => (tendsto_mass hL ht (fun _ => 1) hK hl).sub_const _) ?_))
  intro m j r _ _
  apply sub_nonneg.mpr
  have hw := ratio_many hv hρ hL hT one_pos m j n hn n le_rfl
  rw [Nat.sub_self,torusPart,part_zero] at hw
  have h₁ : ∀ _ : Perm (Fin n), 0 ≤ (1:ℝ) := fun _ => zero_le_one
  have he := grid_mass hv.measurable hL hT m j h₁
  change z v L T m j (fun _ : Perm (Fin n) => 1) = _ at he
  rw [z_const hv.measurable hT, ENNReal.ofReal_one,one_mul] at he
  rw [he,← ENNReal.ofReal_mul ha.le] at hw
  rw [div_le_iff₀ ha,mul_comm]
  exact ENNReal.one_le_ofReal.mp hw

theorem compare (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F G : Perm (Fin n) → ℝ} (hF : ∀ π, 0 ≤ F π) (hG : ∀ π, 0 ≤ G π)
    (h : ∀ m j : ℕ,
      z v L T m j F ≤ z v L T m j G) :
    boseMean v L T n (fun π _ => F π) ≤ boseMean v L T n (fun π _ => G π) := by
  rw [mean_eq,mean_eq]
  have hm := hv.measurable
  have ht : 0 < 1 / T := one_div_pos.2 hT
  refine div_le_div_of_nonneg_right ?_ (partition_pos hv hL hT n).le
  refine sub_nonneg.mp (nonneg_of_grid hm L ht
    (F := fun K => mass L K G - mass L K F)
    (fun _ _ hK hlim => (tendsto_mass hL ht G hK hlim).sub (tendsto_mass hL ht F hK hlim)) ?_)
  intro m j r _ _
  apply sub_nonneg.mpr
  have he := h m j
  unfold z at he
  rw [grid_mass hm hL hT _ _ hF,grid_mass hm hL hT _ _ hG] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mass_nonneg (isDominated_gridKernel hm L ht m _) hG)).mp he

theorem mean_const (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (c : ℝ) :
    boseMean v L T n (fun _ _ => c) = c := by
  rw [mean_eq,div_eq_iff (partition_pos hv hL hT n).ne',
    partitionFunction_zero hv.measurable hL hT,Complex.ofReal_re,← mass_one]
  unfold mass
  simp_rw [one_mul,← Finset.mul_sum]
  ring

def term (v : Space → ℝ≥0∞) (L T : ℝ) (m j n k : ℕ) : ℝ≥0∞ :=
  BoseGas2D.Gas.Disk.cycleTerm (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1))))
    (legEnergy v L (1 / T / (j + 1)) m) n k

theorem sum_eq (hv : IsRepulsive v) (L : ℝ) (hT : 0 < T) (m j n : ℕ) (f : ℕ → ℝ) :
    ((n+1 : ℕ) : ℝ≥0∞) * z v L T m j (n := n+1) (fun π => f (orbit π 0).card) =
      ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (f (i+1)) * term v L T m j (n-i) (i+1) :=
  sorted (measurable_legKernel (measurable_periodicHeat L (by positivity)) j)
    (measurable_legEnergy hv.measurable L _ m j) n (fun k => ENNReal.ofReal (f k))

theorem mean_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m j : ℕ, (∑ i ∈ Finset.range (n+1),
      ENNReal.ofReal (f (i+1)) * term v L T m j (n-i) (i+1)) ≤
        ((n+1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal C * torusPart v L T m j (n+1))) :
    tagMean v L T n f ≤ C := by
  unfold tagMean
  refine le_trans (compare hv hL hT (F := fun π => f (orbit π 0).card) (G := fun _ => C)
    (fun _ => hf _) (fun _ => hC) ?_) (mean_const hv hL hT _ C).le
  intro m j
  rw [z_const hv.measurable hT]
  apply (ENNReal.mul_le_mul_iff_right (by positivity : ((n+1 : ℕ) : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)).mp
  rw [sum_eq hv L hT]
  exact h m _

end Bulk.Tag
