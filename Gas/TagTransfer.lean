module

public import Gas.TagGrid
public import BoseGas2D.Gas.LimitLower
import BoseGas2D.Gas.LegsBasic
import BoseGas2D.Gas.LoopGasSplit

/-! # Unnormalized cycle sums and normalized tags -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Tag
open Limit Disk

variable {v : ℝ → ℝ≥0∞} {ρ L T : ℝ} {n : ℕ}

def z (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j : ℕ) (F : Perm (Fin n) → ℝ) : ℝ≥0∞ :=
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

theorem compare (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    {F G : Perm (Fin n) → ℝ} (hF : ∀ π, 0 ≤ F π) (hG : ∀ π, 0 ≤ G π)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      z (disk ρ) L T m (2 ^ p - 1) F ≤ z (disk ρ) L T m (2 ^ p - 1) G) :
    boseMean ρ L T n (fun π _ => F π) ≤ boseMean ρ L T n (fun π _ => G π) := by
  rw [mean_eq,mean_eq]
  have hv := measurable_disk ρ
  have ht : 0 < 1 / T := one_div_pos.2 hT
  refine div_le_div_of_nonneg_right ?_ (Disk.partition_pos hρ hL hT n).le
  refine sub_nonneg.mp (LimitLower.nonneg_of_dyadic hv L ht
    (F := fun K => mass L K G - mass L K F)
    (fun _ _ hK hlim => (tendsto_mass hL ht G hK hlim).sub (tendsto_mass hL ht F hK hlim)) ?_)
  intro m hm
  obtain ⟨p₀,hp⟩ := h m hm
  refine ⟨p₀,fun p hi => sub_nonneg.mpr ?_⟩
  have he := hp p hi
  unfold z at he
  rw [grid_mass hv hL hT _ _ hF,grid_mass hv hL hT _ _ hG] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mass_nonneg (isDominated_gridKernel hv L ht m _) hG)).mp he

theorem mean_const (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (c : ℝ) :
    boseMean ρ L T n (fun _ _ => c) = c := by
  rw [mean_eq,div_eq_iff (Disk.partition_pos hρ hL hT n).ne',
    partitionFunction_zero (measurable_disk ρ) hL hT,Complex.ofReal_re,← mass_one]
  unfold mass
  simp_rw [one_mul,← Finset.mul_sum]
  ring

def term (ρ L T : ℝ) (m j n k : ℕ) : ℝ≥0∞ :=
  Disk.cycleTerm (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1))))
    (legEnergy (disk ρ) L (1 / T / (j + 1)) m) n k

theorem sum_eq (ρ L : ℝ) (hT : 0 < T) (m j n : ℕ) (f : ℕ → ℝ) :
    ((n+1 : ℕ) : ℝ≥0∞) * z (disk ρ) L T m j (n := n+1) (fun π => f (orbit π 0).card) =
      ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (f (i+1)) * term ρ L T m j (n-i) (i+1) :=
  sorted (measurable_legKernel (measurable_periodicHeat L (by positivity)) j)
    (measurable_legEnergy (measurable_disk ρ) L _ m j) n (fun k => ENNReal.ofReal (f k))

theorem mean_le (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m j : ℕ, (∑ i ∈ Finset.range (n+1),
      ENNReal.ofReal (f (i+1)) * term ρ L T m j (n-i) (i+1)) ≤
        ((n+1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal C * torusPart (disk ρ) L T m j (n+1))) :
    tagMean ρ L T n f ≤ C := by
  unfold tagMean
  refine le_trans (compare hρ hL hT (F := fun π => f (orbit π 0).card) (G := fun _ => C)
    (fun _ => hf _) (fun _ => hC) ?_) (mean_const hρ hL hT _ C).le
  intro m _
  refine ⟨0, fun p _ => ?_⟩
  rw [z_const (measurable_disk ρ) hT]
  apply (ENNReal.mul_le_mul_iff_right (by positivity : ((n+1 : ℕ) : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)).mp
  rw [sum_eq ρ L hT]
  exact h m _

end BoseGas2D.Gas.Tag
