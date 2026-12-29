module

public import Bulk.GemIntegral

/-! # Discretizing the size-biased integral at all possible remaining particle counts -/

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


lemma arithmetic (n : ℕ) : ∑ i ∈ range n, (i:ℝ) = n * ((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ];ring

lemma linear_sum (hn : 0 < n) (c : ℝ) :
    (∑ i ∈ range n, 2*c*((i:ℝ)/n)) = c * ((n:ℝ)-1) := by
  rw [← mul_sum,← sum_div,arithmetic]
  field_simp

lemma grid_upper (hn : 0 < n) {f : ℝ → ℝ}
    (hf : ∀ {a b : ℝ}, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
      |f a - f b| ≤ (2*c)*|a-b|) :
    ∑ i ∈ range n, f (i/n) ≤ (n:ℝ)*(∫ x in (0:ℝ)..1, f x) + c := by
  have hp : 0 < (n:ℝ) := by positivity
  let g (x : ℝ) := 2*c*x + f x
  have hm : MonotoneOn g (Set.Icc (0:ℝ) 1) := by
    intro a ha b hb h
    have he := (abs_le.mp (hf ha hb)).2
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
    unfold g; linarith
  have hu : MonotoneOn (fun t : ℝ => g (t/n)) (Set.Icc 0 (0+n)) := by
    rw [zero_add]
    have hh {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) n) :
        t / n ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg h.1 hp.le,(div_le_one hp).mpr h.2⟩
    exact fun _ hx _ hy h => hm (hh hx) (hh hy) (div_le_div_of_nonneg_right h hp.le)
  have hr := MonotoneOn.sum_le_integral (a:=n) hu
  simp only [zero_add,intervalIntegral.integral_comp_div g hp.ne',zero_div,div_self hp.ne',
    smul_eq_mul] at hr
  have hg : IntervalIntegrable g volume 0 1 :=
    MonotoneOn.intervalIntegrable (by rwa [Set.uIcc_of_le zero_le_one])
  have hl : IntervalIntegrable (fun t : ℝ => 2*c*t) volume 0 1 :=
    (show Continuous (fun t : ℝ => 2*c*t) by fun_prop).intervalIntegrable _ _
  have hfi : IntervalIntegrable f volume 0 1 := by
    simpa [g] using hg.sub hl
  unfold g at hr
  rw [sum_add_distrib,linear_sum hn,intervalIntegral.integral_add hl hfi,
    intervalIntegral.integral_const_mul,integral_id] at hr
  linarith only [hr]

lemma grid (hn : 0 < n) {f : ℝ → ℝ}
    (hf : ∀ {a b : ℝ}, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
      |f a - f b| ≤ (2*c)*|a-b|) :
    |(∑ i ∈ range n, f (i/n)) - (n:ℝ)*(∫ x in (0:ℝ)..1, f x)| ≤ c := by
  have hg := grid_upper hn (f:=fun x => -f x) (c:=c) (fun ha hb => by
    rw [neg_sub_neg,abs_sub_comm (f _)]
    exact hf ha hb)
  rw [sum_neg_distrib,intervalIntegral.integral_neg] at hg
  rw [abs_le]
  constructor <;> linarith only [hg,grid_upper hn hf]

lemma Test.discrete (hF : Test F c) (hn : 0 < n) :
    |(∑ j ∈ range n, pdOne (PD.shrink F (1-(j:ℝ)/n))) - (n:ℝ)*pdOne F| ≤ c := by
  let f (a : ℝ) := pdOne (PD.shrink F a)
  have he : pdOne F = ∫ t in (0:ℝ)..1, f (1-t) := by
    rw [intervalIntegral.integral_comp_sub_left f,sub_self,sub_zero,← interval f]
    exact hF.recursion
  have hf {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
      |f (1-a) - f (1-b)| ≤ 2*c*|a-b| := by
    have hc : 1-a ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
    have hd : 1-b ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hb.2,sub_le_self _ hb.1⟩
    simpa only [sub_sub_sub_cancel_left,abs_sub_comm b a] using hF.pd_lip hc hd
  rw [he]
  exact grid hn (f:=fun a => f (1-a)) hf

end Bulk.PD
