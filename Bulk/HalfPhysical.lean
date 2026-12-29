module

public import Bulk.HalfCore
public import Bulk.HalfTorus
public import Bulk.TagTransfer

/-! # The projected trace and the marked trace are the original Gibbs sums -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv
open scoped ENNReal Nat
namespace Bulk.Half
open RareArms Chessboard Limit

variable {v : Space → ℝ≥0∞} {L T t : ℝ} {n : ℕ}

lemma sector (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (π : Perm (Fin n)) :
    (∫⁻ X, line (heat hv hL ht n) π X ∂confM (box L) n) =
      ENNReal.ofReal (Tag.weight L (planeKernel v L t) π) := by
  have := isFiniteMeasure_cellVol hL n
  have hp := isDominated_planeKernel (ι:=Fin n) hv.measurable L ht
  have hu := (isFrame_closed hL n π).tsum_lintegral hp hL ht isWeight_one fun _ => zero_le_one
  simp only [one_mul, ENNReal.ofReal_one, mul_one] at hu
  change (∫⁻ X, line (heat hv hL ht n) π X ∂Slab.cellConf L n) = _
  rw [← Slab.cellVol_eq,Tag.weight,← hu]
  simp only [line,heat_sum,Kernel.lifted]
  rw [lintegral_tsum fun u => ((isFrame_closed hL n π).measurable_kernel hp L u).ennreal_ofReal.aemeasurable]

lemma heat_tr (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    tr (heat hv hL (one_div_pos.mpr hT) n) = ENNReal.ofReal (partitionFunction v L T n 0).re := by
  have ht := one_div_pos.mpr hT
  have hp := isDominated_planeKernel (ι:=Fin n) hv.measurable L ht
  rw [partitionFunction_zero hv.measurable hL hT,Complex.ofReal_re,← Tag.mass_one,Tag.mass,
    ← inv_factorial_mul_ofReal]
  simp only [one_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun π _ => Tag.weight_nonneg hp π]
  exact congrArg _ (Finset.sum_congr rfl fun π _ => sector hv hL ht π)

variable {F : Perm (Fin (n+1)) → ℝ} {k : ℕ} {a₀ : ℝ}

lemma heat_moment (hf : Estimate F k a₀) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) :
    moment F (heat hv hL (one_div_pos.mpr hT) (n+1)) =
    ENNReal.ofReal (boseMean v L T (n+1) (fun π _ => F π) * (partitionFunction v L T (n+1) 0).re) := by
  have ht := one_div_pos.mpr hT
  have hp := isDominated_planeKernel (ι:=Fin (n+1)) hv.measurable L ht
  rw [Tag.mean_eq v L T (n:=n+1) F,
    div_mul_cancel₀ _ (Tag.partition_pos hv hL hT _).ne',Tag.mass,← inv_factorial_mul_ofReal,
    ENNReal.ofReal_sum_of_nonneg fun π _ => mul_nonneg (hf.nonneg π) (Tag.weight_nonneg hp π)]
  unfold moment
  congr 1
  exact Finset.sum_congr rfl fun π _ => by rw [sector,ENNReal.ofReal_mul (hf.nonneg π)]

end Bulk.Half
