module

public import Gas.GaugeSteps
public import BoseGas2D.Gas.SlabMean
import BoseGas2D.Gas.GasLimitKernels

/-! # A marked time slice and a marked coordinate -/

public section
open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Gauge
open Chessboard RareArms
open WaitLower (kp gk)

variable {v : ℝ → ℝ≥0∞} {L T h : ℝ} {m n j : ℕ}

theorem kp_val (hv : Measurable v) (L h : ℝ) (m n j : ℕ) (X Y : Fin n → Plane) :
    (kp (step hv L h m n) j).val X Y = (kp (gk hv L h m n) j).1 X Y := by
  unfold ConfKer.val kp
  rw [rightProd_coe]
  rfl

theorem opened (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m n j : ℕ) (x y : Plane) :
    gridOpen v L T m j n x y =
      ((n+1:ℕ) : ℝ≥0∞) * ∫⁻ X, avg (kp (step hv L (1/T/(j+1)) m (n+1)) j)
        (Fin.cons x X) (Fin.cons y X) ∂confM (boxM L) n := by
  let A := kp (step hv L (1/T/(j+1)) m (n+1)) j
  have hm (π : Equiv.Perm (Fin (n+1))) : Measurable fun X : Fin n → Plane =>
      A.val (Fin.cons x X) ((Fin.cons y X) ∘ π) :=
    A.measurable_comp (WaitLower.measurable_consC n x)
      (measurable_relabel π (WaitLower.measurable_consC n y))
  rw [WaitLower.gridOpen_eq hv hL hT, show (fun X : Fin n → Plane =>
    avg A (Fin.cons x X) (Fin.cons y X)) =
    fun X => ((n+1)! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin (n+1)),
      A.val (Fin.cons x X) ((Fin.cons y X) ∘ π) from rfl,
    lintegral_const_mul _ (Finset.measurable_fun_sum _ fun π _ => hm π),
    lintegral_finsetSum _ fun π _ => hm π]
  have he : ((n+1:ℕ):ℝ≥0∞) * ((n+1)! : ℝ≥0∞)⁻¹ = (n ! : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_right_inj (Slab.factorial_ne_zero' n) (ENNReal.natCast_ne_top n.factorial),
      ← mul_assoc,mul_comm (n ! : ℝ≥0∞),← Nat.cast_mul,← Nat.factorial_succ,
      ENNReal.mul_inv_cancel (Slab.factorial_ne_zero' _) (ENNReal.natCast_ne_top _),
      ENNReal.mul_inv_cancel (Slab.factorial_ne_zero' _) (ENNReal.natCast_ne_top _)]
  rw [← mul_assoc,he]
  simp only [A,kp_val]

open Slab in
theorem chain_avg (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (m n j : ℕ) (X : Fin n → Plane) :
    chainK L h j (fun _ Z => ENNReal.ofReal (Real.exp (-h * energy v L m Z))) X X =
      (n ! : ℝ≥0∞) * avg (kp (step hv L h m n) j) X X := by
  rw [avg,factorial_mul_inv,chainK_const hL hh (isPotential_energy hv L m).measurable
    (Limit.energy_nonneg v L m)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [kp_val]
  exact WaitLower.tsum_gridKernel hv hL hh _ _ _

open Slab in
theorem slice (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j : ℕ)
    {F : (Fin n → Plane) → ℝ≥0∞} (hF : Measurable F) (ht : ∀ X, F X ≠ ⊤) :
    (∫⁻ X, F X * avg (kp (step hv L (1/T/(j+1)) m n) j) X X ∂confM (boxM L) n) =
    gridMean v L T m (fun w : Legs n j => F (fun i => w i 0)) * gridPart v L T m j n := by
  have hh : 0 < 1/T/((j:ℝ)+1) := by positivity
  let U := fun (_ : ℕ) (X : Fin n → Plane) => ENNReal.ofReal (Real.exp (-(1/T/(j+1))*energy v L m X))
  have hU : ∀ i, Measurable (U i) := fun _ => (isPotential_energy hv L m).measurable_exp _
  have hu := measurable_pathWeight hL hh hU j
  have hm : Measurable (fun X : Fin (j+1) → Fin n → Plane =>
      pathWeight L (1/T/(j+1)) U X * F (X 0)) := hu.mul (hF.comp (measurable_pi_apply 0))
  have h0 : (n ! : ℝ≥0∞) * gridPart v L T m j n ≠ 0 := by
    rw [factorial_mul_gridPart,lintegral_legsWeight hv hL hT]
    exact mul_ne_zero (factorial_ne_zero' n)
      (ENNReal.ofReal_pos.mpr (gridTrace_energy_pos hv hL hT m j)).ne'
  have hf : (n ! : ℝ≥0∞) * gridPart v L T m j n ≠ ⊤ := by
    rw [factorial_mul_gridPart,lintegral_legsWeight hv hL hT]; finiteness
  have hfac : (n ! : ℝ≥0∞) ≠ 0 := factorial_ne_zero' n
  rw [← ENNReal.mul_right_inj hfac (ENNReal.natCast_ne_top n.factorial),mul_left_comm _ (gridMean ..),
    gridMean,mul_comm _ ((n ! : ℝ≥0∞) * _),← mul_assoc,ENNReal.mul_inv_cancel h0 hf,one_mul]
  simp_rw [legsWeight_eq hL m hh]
  have hw : Measurable (fun w : Legs n j =>
      pathWeight L (1/T/(j+1)) U (fun k i => w i k) * F (fun i => w i 0)) :=
    hm.comp (swap_measurable n j)
  rw [lintegral_legs L j hw,lintegral_pathM_cons L j hm,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr fun X => ?_
  change _ = ∫⁻ Q : Fin j → Fin n → Plane,
    openWeight L (1/T/(j+1)) U X (Fin.cons X Q) * F X
  rw [lintegral_mul_const' _ _ (ht X),lintegral_openWeight hL hh X j hU]
  unfold U
  rw [chain_avg hv hL hh]
  ring

lemma time (T : ℝ) (p : ℕ) :
    1/T/(((2^p-1:ℕ):ℝ)+1) = 1/T/2^p := by
  congr 1
  rw [Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  ring

theorem opened_power (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m n p : ℕ) (x y : Plane) :
    gridOpen v L T m (2^p-1) n x y =
      ((n+1:ℕ) : ℝ≥0∞) * ∫⁻ X, avg (dyadicPow p (step hv L (1/T/2^p) m (n+1)))
        (Fin.cons x X) (Fin.cons y X) ∂confM (boxM L) n := by
  rw [opened hv hL hT,power,time]

theorem slice_power (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m p : ℕ)
    {F : (Fin n → Plane) → ℝ≥0∞} (hF : Measurable F) (ht : ∀ X, F X ≠ ⊤) :
    (∫⁻ X, F X * avg (dyadicPow p (step hv L (1/T/2^p) m n)) X X ∂confM (boxM L) n) =
    gridMean v L T m (fun w : Legs n (2^p-1) => F (fun i => w i 0)) *
      gridPart v L T m (2^p-1) n := by
  simpa only [power,time] using slice hv hL hT m (2^p-1) hF ht

end BoseGas2D.Gas.Gauge
