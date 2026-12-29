module

public import Bulk.HalfAux
public import Bulk.Physical
public import Bulk.UnfoldGrid

/-! # Deleting the interaction of a single marked particle

The bound is proved for the ordered kernel on the cover, before the winding
vectors are summed. The energy of all other particles is retained.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Bulk.Half
open Kernel Limit

variable {n : ℕ}

lemma int_split {S : Type} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    {f : S → ℝ≥0∞} {g : (Fin n → S) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ Z : Fin (n+1) → S, f (Z 0) * g (drop Z) ∂Measure.pi fun _ => ν) =
      (∫⁻ z, f z ∂ν) * ∫⁻ X, g X ∂Measure.pi fun _ => ν := by
  rw [Unfold.lintegral_pi_cons _ (by fun_prop)]
  simp only [drop,Function.comp_def,Fin.cons_zero,Fin.cons_succ]
  simp_rw [lintegral_const_mul _ hg]
  rw [lintegral_mul_const _ hf]

lemma energy_drop (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : Fin (n+1) → Space) :
    energy v L m (drop X) ≤ energy v L m X := by
  unfold energy
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Fin.sum_univ_succ]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => ?_)
    (Finset.sum_le_sum fun i _ => ?_)
  · split <;> simp
  rw [Fin.sum_univ_succ]
  refine le_add_of_nonneg_of_le (by split <;> simp) ?_
  simp [drop]

variable {v : Space → ℝ≥0∞} {L t h : ℝ}

lemma free_drop (hh : 0 < h) (X Y : Fin (n+1) → Space) :
    ENNReal.ofReal (freeKernel h X Y) = ENNReal.ofReal (Bulk.heat h (Y 0-X 0)) *
      ENNReal.ofReal (freeKernel h (drop X) (drop Y)) := by
  unfold freeKernel
  rw [Fin.prod_univ_succ,ENNReal.ofReal_mul ((Trotter.heat_pos hh _).le)]
  rfl

def steps (v : Space → ℝ≥0∞) (L h : ℝ) (m j : ℕ) (X Y : Fin n → Space) :=
  ENNReal.ofReal (gridKernel (energy v L m) h j X Y)

lemma step_meas (hv : Measurable v) (L h : ℝ) (m j : ℕ) :
    Measurable (Function.uncurry (steps (n:=n) v L h m j)) :=
  Cut.measurable_ofReal_gridKernel (measurable_energy hv L m) h j

lemma step_join (hv : Measurable v) (L : ℝ) (hh : 0 < h) (m j : ℕ) (X Y : Fin n → Space) :
    steps v L h m (j+1) X Y = ∫⁻ Z, steps v L h m 0 X Z * steps v L h m j Z Y :=
  Cut.ofReal_gridKernel_succ' (measurable_energy hv L m) (energy_nonneg v L m) hh j X Y

lemma step_first (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (m : ℕ) (X Y : Fin (n+1) → Space) :
    steps v L h m 0 X Y ≤ ENNReal.ofReal (Bulk.heat h (Y 0-X 0)) *
      steps v L h m 0 (drop X) (drop Y) := by
  unfold steps
  rw [Cut.ofReal_gridKernel_zero hh,Cut.ofReal_gridKernel_zero hh,free_drop hh,mul_left_comm]
  have he := mul_le_mul_of_nonpos_left (energy_drop v L m X) (neg_nonpos.mpr hh.le)
  exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)) _) _

lemma step_drop (hv : Measurable v) (L : ℝ) (hh : 0 < h) (m j : ℕ) (X Y : Fin (n+1) → Space) :
    steps v L h m j X Y ≤ ENNReal.ofReal (Bulk.heat ((j+1)*h) (Y 0-X 0)) *
      steps v L h m j (drop X) (drop Y) := by
  induction j generalizing X with
  | zero => simpa using step_first v L hh m X Y
  | succ j ih =>
    let f (z : Space) := ENNReal.ofReal (Bulk.heat h (z-X 0)) *
      ENNReal.ofReal (Bulk.heat ((j+1)*h) (Y 0-z))
    let g (Z : Fin n → Space) := steps v L h m 0 (drop X) Z * steps v L h m j Z (drop Y)
    have hf : Measurable f := by unfold f; fun_prop
    have hg : Measurable g := ((step_meas hv L h m 0).comp measurable_prodMk_left).mul
      ((step_meas hv L h m j).comp measurable_prodMk_right)
    rw [step_join hv L hh,step_join hv L hh]
    refine le_trans (b:=(∫⁻ Z : Fin (n+1) → Space, f (Z 0) * g (drop Z))) ?_ (le_of_eq ?_)
    · refine lintegral_mono fun Z => ?_
      exact (mul_le_mul' (step_first v L hh m X Z) (ih Z)).trans_eq (mul_mul_mul_comm _ _ _ _)
    rw [volume_pi,int_split volume hf hg,volume_pi]
    unfold f
    rw [Unfold.lintegral_heat_mul_heat hh (by positivity)]
    rw [show h + ((j:ℝ)+1)*h = (((j+1:ℕ):ℝ)+1)*h by push_cast; ring]

lemma plane_drop (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (X Y : Fin (n+1) → Space) :
    lifted v L t X Y ≤ ENNReal.ofReal (Bulk.heat t (Y 0-X 0)) *
      lifted v L t (drop X) (drop Y) := by
  let m := cutoff hv hL
  have lim {k : ℕ} (P Q : Fin k → Space) :
      Tendsto (fun j : ℕ => steps v L (t / (j+1)) m j P Q) atTop (𝓝 (lifted v L t P Q)) := by
    rw [lifted,plane_eq hv hL ht]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_gridKernel_energy hv.measurable L ht m P Q)
  refine le_of_tendsto_of_tendsto' (lim X Y)
    (ENNReal.Tendsto.const_mul (lim (drop X) (drop Y)) (Or.inr ENNReal.ofReal_ne_top)) fun j => ?_
  have h := step_drop hv.measurable L (show 0 < t/((j:ℝ)+1) by positivity) m j X Y
  rwa [mul_div_cancel₀ _ (by positivity : (j:ℝ)+1 ≠ 0)] at h

end Bulk.Half
