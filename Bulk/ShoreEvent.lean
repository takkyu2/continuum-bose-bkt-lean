module

public import Bulk.ShoreFold
public import Bulk.Unfold

/-! # The grid sector with a local test is the corresponding masked trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset
open scoped ENNReal Nat
variable {Y : ℕ → ℝ → ℝ≥0∞} {Z : ℕ → ℝ≥0∞} {P : ℕ → ℝ}
  {a b t q L r x D ε C T : ℝ} {B n k i m j : ℕ} {v : Space → ℝ≥0∞}
open Filter Topology Limit
open BoseGas2D.Gas (links pairSum)
variable {f : Space → ℝ}

lemma mask_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (hf : Measurable f) (hp : ∀ x u, f (x+period L u) = f x)
    (m j : ℕ) (π : Perm (Fin n)) :
    mass (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1))))
        (legEnergy v L (1 / T / (j + 1)) m) B (start f) a π =
      ENNReal.ofReal (Tag.weight L (mask B f a π
        (gridKernel (energy v L m) (1 / T / (j + 1)) j)) π) := by
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  let h := 1 / T / (j + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hu := (isFrame_closed hL n π).tsum_lintegral
    (dominated (B:=B) (a:=a) hf π (isDominated_gridKernel hv L ht m j))
    hL ht isWeight_one fun _ => zero_le_one
  simp only [one_mul, ENNReal.ofReal_one, mul_one] at hu
  rw [← fold_event hv hL hh hf hp,Tag.weight,← hu,mass]
  unfold dens
  simp_rw [links_tsum_eq,mul_one,← ENNReal.tsum_mul_right]
  erw [lintegral_tsum fun u => ((Unfold.measurable_gasWeight hv L h m j n π u).mul
    ((gate_meas a).comp (total_meas (start_meas hf j) B π))).aemeasurable]
  refine tsum_congr fun u => ?_
  exact (lift_event hv hh hf m j n π u).symm

lemma event_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (hf : Measurable f) (hp : ∀ x u, f (x+period L u) = f x)
    (m j n : ℕ) :
    tail (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1))))
        (legEnergy v L (1 / T / (j + 1)) m) B (start f) n a =
      ENNReal.ofReal (event (n:=n) L B f a
        (gridKernel (energy v L m) (1 / T / (j + 1)) j)) := by
  rw [tail,event,← inv_factorial_mul_ofReal,ENNReal.ofReal_sum_of_nonneg (fun π _ =>
    Tag.weight_nonneg (dominated hf π (isDominated_gridKernel hv L (one_div_pos.2 hT) m j)) π)]
  simp_rw [mask_eq hv hL hT hf hp]

lemma base_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (m j n : ℕ) :
    base (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1))))
        (legEnergy v L (1 / T / (j + 1)) m) n =
      ENNReal.ofReal (Tag.mass L (gridKernel (energy v L m) (1 / T / (j + 1)) j)
        (fun _ : Perm (Fin n) => 1)) := by
  simpa only [base, ENNReal.ofReal_one,one_mul] using
    Tag.grid_mass hv hL hT m j (F:=fun _ : Perm (Fin n) => 1) (fun _ => zero_le_one)

end Bulk.Shore
