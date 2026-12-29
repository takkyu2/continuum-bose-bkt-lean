module

public import Bulk.GemStick

/-! # Measurability of ranked stick-breaking tests by finite truncation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}
open MeasureTheory
open scoped unitInterval


variable {w : ℕ → ℝ}

lemma Profile.masked (h : Profile w) (S : Finset ℕ) : Profile (mask S w) := by
  have hn : ∀ i, 0 ≤ mask S w i := by intro i;unfold mask;split;exact h.nn _;exact le_rfl
  have hs : Summable (mask S w) := .of_nonneg_of_le hn (mask_le h.nn S) h.sums
  exact ⟨hn,hs,(hs.tsum_le_tsum (mask_le h.nn S) h.sums).trans h.mass⟩

lemma mask_cost (hw : Profile w) (S : Finset ℕ) :
    gap (mask S w) w = (∑' i, w i) - ∑ i ∈ S, w i := by
  have he (i : ℕ) : |mask S w i - w i| = w i - mask S w i := by
    rw [abs_of_nonpos (sub_nonpos.mpr (mask_le hw.nn S i)),neg_sub]
  have h : ∑' i, mask S w i = ∑ i ∈ S, w i := by
    rw [tsum_eq_sum (s:=S) (fun i hi => by simp [mask,hi])]
    exact sum_congr rfl fun i hi => ite_eq_left hi
  unfold gap
  simp_rw [he]
  rw [hw.sums.tsum_sub (hw.masked S).sums,h]

lemma mask_pair (u v : ℕ → ℝ) (S : Finset ℕ) :
    gap (mask S u) (mask S v) = ∑ i ∈ S, |u i - v i| := by
  unfold gap
  rw [tsum_eq_sum (s:=S) (fun i hi => by simp [mask,hi])]
  exact sum_congr rfl fun i hi => by simp [mask,hi]

lemma Test.compare (hF : Test F c) {u z : ι → ℝ} (hu : Profile u) (hz : Profile z) :
    |F (rank u) - F (rank z)| ≤ c * gap u z :=
  (hF.lip hu.sorted hz.sorted).trans (mul_le_mul_of_nonneg_left (contraction hu hz) hF.rate)

lemma Test.truncate (hF : Test F c) (hw : Profile w) :
    Tendsto (fun n => F (rank (mask (range n) w))) atTop (𝓝 (F (rank w))) := by
  have ht := ((tendsto_const_nhds (x:=∑' i, w i)).sub hw.sums.hasSum.tendsto_sum_nat).const_mul c
  rw [sub_self,mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [Real.norm_eq_abs]
  exact (hF.compare (hw.masked (range n)) hw).trans_eq (congrArg (c * ·) (mask_cost hw _))

lemma sticks_cts (j : ℕ) : Continuous (fun u : Stream => sticks u j) := by
  unfold sticks residual
  fun_prop

lemma Test.partial (hF : Test F c) (n : ℕ) :
    Continuous (fun u => F (rank (mask (range n) (sticks u)))) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have ht (i : ℕ) : Tendsto (fun v => |sticks v i - sticks u i|) (𝓝 u) (𝓝 0) := by
    simpa using (((sticks_cts i).tendsto u).sub_const (sticks u i)).abs
  have he := (tendsto_finsetSum (range n) (fun i _ => ht i)).const_mul c
  simp only [sum_const_zero,mul_zero] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_) he
  rw [Real.norm_eq_abs]
  exact (hF.compare ((sticks_profile v).masked _) ((sticks_profile u).masked _)).trans_eq
    (congrArg (c * ·) (mask_pair _ _ _))

def observe (F : (ℕ → ℝ) → ℝ) (u : Stream) := F (rank (sticks u))

def pdOne (F : (ℕ → ℝ) → ℝ) := ∫ u, observe F u ∂joint

lemma Test.measurable (hF : Test F c) : Measurable (observe F) := by
  refine measurable_of_tendsto_metrizable (fun n => (hF.partial n).measurable)
    (tendsto_pi_nhds.mpr fun u => ?_)
  exact hF.truncate (sticks_profile u)

lemma Test.integrable (hF : Test F c) : Integrable (observe F) joint := by
  refine (integrable_const (1:ℝ)).mono' hF.measurable.aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  have h := hF.value (sticks_profile u).sorted
  rw [Real.norm_eq_abs,observe,abs_of_nonneg h.1]
  exact h.2

end Bulk.PD
