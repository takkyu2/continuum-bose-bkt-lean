module

public import Bulk.FluxTrace

/-! # Allowing the observable of the permutation to depend on total winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Flux
open MeasureTheory RareArms Chessboard Kernel Block Finset
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}


open Limit

def mean (v : Space → ℝ≥0∞) (L T : ℝ) (F : Test n) :=
  boseMean v L T n fun π u => F (∑ i, u i) π

def Limited (F : Test n) := ∀ π, ∃ C : ℝ, 0 ≤ C ∧ ∀ w, |F w π| ≤ C

variable {F H : Test n}

lemma limited_const (D : Perm (Fin n) → ℝ) : Limited (fun _ => D) :=
  fun π => ⟨|D π|,abs_nonneg _,fun _ => le_rfl⟩

lemma limited_unit (h : ∀ w π, 0 ≤ F w π ∧ F w π ≤ 1) : Limited F :=
  fun π => ⟨1,zero_le_one,fun w => (abs_of_nonneg (h w π).1).le.trans (h w π).2⟩

lemma Limited.add (hf : Limited F) (hh : Limited H) : Limited (fun w π => F w π + H w π) := by
  intro π
  obtain ⟨C,hC,h₁⟩ := hf π
  obtain ⟨D,hD,h₂⟩ := hh π
  exact ⟨C+D,add_nonneg hC hD,fun w => (abs_add_le _ _).trans (add_le_add (h₁ w) (h₂ w))⟩

lemma Limited.scale (hf : Limited F) (c : ℝ) : Limited (fun w π => c * F w π) := by
  intro π
  obtain ⟨C,hC,h⟩ := hf π
  exact ⟨|c| * C,by positivity,fun w => by rw [abs_mul];exact mul_le_mul_of_nonneg_left (h w) (abs_nonneg _)⟩

lemma Limited.allowed (hf : Limited F) (π : Perm (Fin n)) :
    IsWeight (fun u : Lifts n => F (∑ i, u i) π) := by
  obtain ⟨C,hC,h⟩ := hf π
  exact ⟨C,hC,fun u => (h _).trans (le_mul_of_one_le_right hC (one_le_windFactor u))⟩

lemma Limited.sums (hf : Limited F) (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T)
    (π : Perm (Fin n)) :
    Summable fun u => F (∑ i, u i) π * liftTrace v L T π u := by
  have := isFiniteMeasure_cellVol hl n
  exact (isFrame_closed hl n π).summable_weight
    (isDominated_planeKernel hv.measurable L (one_div_pos.mpr ht)) hl (one_div_pos.mpr ht) (hf.allowed π)

lemma mono (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T) (hf : Limited F) (hh : Limited H)
    (he : ∀ w π, F w π ≤ H w π) : mean v L T F ≤ mean v L T H := by
  unfold mean boseMean
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => ?_)
    (by positivity)) (Tag.partition_pos hv hl ht _).le
  refine Summable.tsum_le_tsum (fun u => mul_le_mul_of_nonneg_right (he _ π) ?_)
    (hf.sums hv hl ht π) (hh.sums hv hl ht π)
  exact shiftTrace_nonneg (isDominated_planeKernel hv.measurable L (one_div_pos.mpr ht)) u

lemma add (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T) (hf : Limited F) (hh : Limited H) :
    mean v L T (fun w π => F w π + H w π) = mean v L T F + mean v L T H := by
  unfold mean boseMean
  simp only [add_mul,← add_div,← mul_add,← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun π _ => (hf.sums hv hl ht π).tsum_add (hh.sums hv hl ht π)

lemma scale (v : Space → ℝ≥0∞) (L T c : ℝ) (F : Test n) :
    mean v L T (fun w π => c * F w π) = c * mean v L T F := by
  unfold mean boseMean
  simp only [mul_assoc c,tsum_mul_left,← mul_sum]
  ring

lemma mean_const (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T) (n : ℕ) (c : ℝ) :
    mean (n:=n) v L T (fun _ _ => c) = c := Tag.mean_const hv hl ht _ _

end Bulk.Half.Flux
