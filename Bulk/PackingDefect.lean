module

public import Bulk.PackingFamily

/-! # The initial time drops out exactly under the conditional laws -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

variable {A τ : ℝ} {b c : ι → Space} {μ : ι → Measure (Trace j)} [∀ i, IsProbabilityMeasure (μ i)]

lemma Family.edge (f : Family v L ζ A h B b c μ) (i k : ι)
    (hne : i ≠ k) (m : ℕ) (w : Trace j) (hw : w 0 = b i) :
    ∫ y, 1-Real.exp (-legEnergy v L h m w y) ∂μ k ≤
      ∑ l : Fin j, h*payment v L m (w l.succ) l (μ k) := by
  have hh := f.step
  have hv := f.gd.rep.measurable
  have hd : Measurable (fun y : Trace j => 1-Real.exp (-legEnergy v L h m w y)) :=
    measurable_const.sub ((measurable_legEnergy hv L h m j).comp
      (measurable_const.prodMk measurable_id)).neg.exp
  have he : Integrable (fun y : Trace j => 1-Real.exp (-legEnergy v L h m w y)) (μ k) := by
    refine (integrable_const (1:ℝ)).mono' hd.aestronglyMeasurable ?_
    filter_upwards with y
    have h0 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (legEnergy_nonneg v L hh.le m w y))
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h0)]
    exact sub_le_self _ (Real.exp_pos _).le
  have hp (l : Fin j) :
      Integrable (fun y => cost v L m (w l.succ) (y l.succ)) (μ k) :=
    cost_int hv L m _ l.succ (μ k)
  have hi := (integrable_finsetSum Finset.univ (fun l _ => hp l)).const_mul h
  refine (integral_mono_ae he hi ?_).trans_eq ?_
  · filter_upwards [(f.law k).start] with y hy
    refine le_trans (show 1-Real.exp (-legEnergy v L h m w y) ≤ legEnergy v L h m w y by
      linarith [Real.add_one_le_exp (-legEnergy v L h m w y)]) ?_
    change h*(∑ l, cost v L m (w l) (y l)) ≤ h*(∑ l : Fin j, cost v L m (w l.succ) (y l.succ))
    rw [Fin.sum_univ_succ,hw,hy,f.origin i k hne m,zero_add]
  · rw [integral_const_mul,integral_finsetSum _ (fun l _ => hp l),Finset.mul_sum]
    rfl

end Bulk.Packing
