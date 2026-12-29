module

public import Bulk.Scale
public import Bulk.MeanCycle
import Bulk.LegsBasic

/-! # Renewal inequality with all finite return lengths -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Disk
namespace Bulk
open Bulk.LoopBounds BoseGas2D.Gas.LoopBounds

variable {v : Space → ℝ≥0∞}

def freeWeight (v : Space → ℝ≥0∞) (r T : ℝ) (k : ℕ) : ℝ :=
  vacuum k / r * Real.exp (-((k:ℝ)^2 * selfCost v k + k * r * strength v) * Real.sqrt T)

def weightCap (v : Space → ℝ≥0∞) (r T P : ℝ) (k : ℕ) : ℝ :=
  vacuum k / r * Real.exp (-((k:ℝ)^2 * (selfCost v k * (1/T * P)) +
    k * (r * thermal T) * (1/T * strength v)))

lemma weight_at_scale {r T : ℝ} (hT : 0 < T) (k : ℕ) :
    weightCap v r T (thermal T) k = freeWeight v r T k := by
  unfold weightCap freeWeight
  rw [← thermal_time hT]
  ring_nf

theorem term_bound (hv : IsRepulsive v) {r L T : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hT : 0 < T) (m j n k : ℕ) (hk : 1 ≤ k)
    {P : ℝ} (hP : 0 ≤ P)
    (hcap : pheat L (1/T) 0 ^ 2 * ENNReal.ofReal (strength v) ≤
        pheat L (k * (1/T)) 0 * ENNReal.ofReal (selfCost v k * P))
    (hn : (n : ℝ) ≤ r * thermal T * L ^ 3) :
    ENNReal.ofReal (r * thermal T * L ^ 3) *
        (ENNReal.ofReal (weightCap v r T P k) * torusPart v L T m j n) ≤
      cycleTerm (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1 : ℝ))))
        (legEnergy v L (1 / T / (j + 1 : ℝ)) m) n k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let h := 1 / T / (j + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht : (j : ℝ) * h + h = 1 / T := by
    rw [← add_one_mul]
    unfold h; field_simp
  let M := blockKernel (hop L h) (m := j + 1)
  have hM : Measurable (Function.uncurry M) := measurable_blockKernel _ _
  have hmass : (∫⁻ w, links M (finRotate k) w ∂Measure.pi fun _ => cellLegs L j) =
      ENNReal.ofReal (L ^ 3) * pheat L (k * (1 / T)) 0 := by
    rw [cycle_mass hL hh hk, ht]
  have hfin : (∫⁻ w, links M (finRotate k) w ∂Measure.pi fun _ => cellLegs L j) ≠ ∞ := by
    rw [hmass]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pheat_ne_top hL (by positivity) _)
  have hu := strength_nn v
  have hc := selfCost_nn v hk
  have hp := thermal_pos hT
  have hz := vacuum_pos hk
  have hstep := mean_cycle_term hM (measurable_legEnergy hv.measurable L h m j)
    (legEnergy_nonneg _ _ hh.le m) (legEnergy_comm _ _ _ m) hk
    (mul_nonneg hc (mul_nonneg (by positivity) hP)) (self_average_bound hv hL hh m hk ht hP hcap)
    hfin (b := (j * h + h) * strength v / L ^ 3) (by positivity)
    (cycle_average hv hL hh m hk) n
  rw [hmass, ht] at hstep
  unfold torusPart
  rw [legKernel_eq_blockKernel hL hh,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ hstep
  have hq : r * thermal T * L ^ 3 * (vacuum k / r) =
      L ^ 3 * (vacuum k * thermal T) := by field_simp
  rw [weightCap,← mul_assoc,hq,← bare hT k, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (mul_le_mul' (mul_le_mul_right le_pheat_zero _)
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))) _
  rw [neg_le_neg_iff]
  calc
    _ ≤ k ^ 2 * (selfCost v k * (1/T * P)) + k * (r * thermal T * L ^ 3) *
        (1 / T * strength v / L ^ 3) := by gcongr
    _ = _ := by field_simp

theorem return_bound (hv : IsRepulsive v) {r L T : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hT : 0 < T) {P : ℝ} (hP : 0 ≤ P)
    (hcap : ∀ k : ℕ, 1 ≤ k →
        pheat L (1/T) 0 ^ 2 * ENNReal.ofReal (strength v) ≤
        pheat L (k * (1/T)) 0 * ENNReal.ofReal (selfCost v k * P)) (m j n B : ℕ) (hB : B ≤ n)
    (hn : (n : ℝ) ≤ r * thermal T * L ^ 3) :
    ∑ k ∈ Finset.Icc 1 B, ENNReal.ofReal (weightCap v r T P k) *
      torusPart v L T m j (n - k) ≤ torusPart v L T m j n := by
  let h := 1 / T / (j + 1 : ℝ)
  let M := legKernel (periodicHeat L h) (j := j)
  let E := legEnergy v L h m (j := j)
  let P := fun n => torusPart v L T m j n
  have hM : Measurable (Function.uncurry M) :=
    measurable_legKernel (measurable_periodicHeat L (by unfold h; positivity)) j
  have hE : Measurable (Function.uncurry E) := measurable_legEnergy hv.measurable L h m j
  have hp := thermal_pos hT
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < r * thermal T * L ^ 3)).ne' ENNReal.ofReal_ne_top).mp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 B, cycleTerm (cellLegs L j) M E (n - k) k := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hk1, hkB⟩ := Finset.mem_Icc.mp hk
      exact term_bound hv hr hL hT m j _ _ hk1 hP (hcap _ hk1)
        ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn)
    _ ≤ ∑ k ∈ Finset.Icc 1 n, cycleTerm (cellLegs L j) M E (n - k) k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hB)
        fun _ _ _ => zero_le
    _ = (n : ℝ≥0∞) * P n := sum_cycleTerm hM hE n
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hn) _

theorem term_free (hv : IsRepulsive v) {r L T : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hT : 0 < T) (hbox : 1/T ≤ L^2) (m j n k : ℕ) (hk : 1 ≤ k)
    (hn : (n : ℝ) ≤ r * thermal T * L ^ 3) :
    ENNReal.ofReal (r * thermal T * L ^ 3) *
        (ENNReal.ofReal (freeWeight v r T k) * torusPart v L T m j n) ≤
      cycleTerm (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1 : ℝ))))
        (legEnergy v L (1 / T / (j + 1 : ℝ)) m) n k := by
  rw [← weight_at_scale hT]
  exact term_bound hv hr hL hT m j n k hk (thermal_pos hT).le (return_cost hT hL hbox hk) hn

theorem return_rec (hv : IsRepulsive v) {r L T : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hT : 0 < T) (hbox : 1/T ≤ L^2) (m j n B : ℕ) (hB : B ≤ n)
    (hn : (n : ℝ) ≤ r * thermal T * L ^ 3) :
    ∑ k ∈ Finset.Icc 1 B, ENNReal.ofReal (freeWeight v r T k) *
      torusPart v L T m j (n - k) ≤ torusPart v L T m j n := by
  simp_rw [← weight_at_scale (v:=v) (r:=r) hT]
  exact return_bound hv hr hL hT (thermal_pos hT).le (fun _ hk => return_cost hT hL hbox hk)
    m j n B hB hn

end Bulk
