module

public import Bulk.PackingGuard
public import Bulk.PackingRare

/-! # Separated arms and their initial boundary layers -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

structure Family (v : Space → ℝ≥0∞) (L ζ A h B : ℝ)
    (b c : ι → Space) (μ : ι → Measure (Trace j)) : Prop where
  gd : Guard v L ζ A
  step : 0 < h
  sep : ∀ i k, i ≠ k → ζ < torusNorm L (b i-b k) ∧ ζ < torusNorm L (c i-c k)
  law : ∀ i, Bridge h B (b i) (c i) (μ i)

variable {A τ : ℝ} {b c : ι → Space} {μ : ι → Measure (Trace j)} [∀ i, IsProbabilityMeasure (μ i)]

lemma Family.tips (f : Family v L ζ A h B b c μ)
    (l : Fin j) (i k : ι) (hne : i ≠ k) :
    ζ < torusNorm L (tip h l (b i) (c i) - tip h l (b k) (c k)) := by
  unfold tip;split
  · exact (f.sep i k hne).1
  · exact (f.sep i k hne).2

lemma Family.early_one (f : Family v L ζ A h B b c μ) (l : Fin j)
    (hl : span h l ≤ τ) (k : ι) (m : ℕ) (x : Space) :
    payment v L m x l (μ k) ≤ A * (near L ζ (tip h l (b k) (c k)) x + toll B τ ζ) := by
  let a := tip h l (b k) (c k)
  have hi := (integrable_const (near L ζ a x)).add (far_int ζ a l (μ k))
  refine le_trans (integral_mono (cost_int f.gd.rep.measurable L m x l.succ (μ k))
    (hi.const_mul A) (fun w => f.gd.charge m a x (w l.succ))) ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ f.gd.pos.le
  change (∫ w, near L ζ a x + far ζ a (w l.succ) ∂μ k) ≤ near L ζ a x + toll B τ ζ
  rw [integral_add (integrable_const _) (far_int ζ a l (μ k)),
    integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl ((f.law k).bad_mean f.step f.gd.sep l hl)

lemma Family.early (f : Family v L ζ A h B b c μ) (l : Fin j)
    (hl : span h l ≤ τ) (S : Finset ι) (i : ι) (hi : i ∉ S) (m : ℕ) (w : Trace j) :
    ∑ k ∈ S, payment v L m (w l.succ) l (μ k) ≤
      A * (bad h ζ (b i) (c i) l w + S.card * toll B τ ζ) := by
  refine le_trans (Finset.sum_le_sum fun k _ => f.early_one l hl k m (w l.succ)) ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (near_sum f.gd.sep (fun k => tip h l (b k) (c k)) S
      (fun k _ u _ => f.tips l k u) (fun k hk => f.tips l k i
        (fun he => hi (he ▸ hk))) (w l.succ)) le_rfl) f.gd.pos.le

lemma Family.origin (f : Family v L ζ A h B b c μ)
    (i k : ι) (hne : i ≠ k) (m : ℕ) :
    cost v L m (b i) (b k) = 0 := by
  have hz := f.gd.sep
  have h := (f.sep i k hne).1
  simp [cost,f.gd.away (b i-b k) (by linarith)]

end Bulk.Packing
