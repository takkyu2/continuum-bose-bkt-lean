module

public import Mathlib

/-! # Averages over arbitrary finite weighted sample spaces -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire



variable {Ω : Type*} [Fintype Ω] {u v : Ω → ℝ}

def avg (w : Ω → ℝ) (F : Ω → ℝ) := ∑ i, w i * F i

structure UnitLaw (w : Ω → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  prob : ∑ i, w i = 1

lemma avg_add (u f g : Ω → ℝ) :
    avg u (fun i => f i + g i) = avg u f + avg u g := by simp [avg,mul_add,Finset.sum_add_distrib]

lemma avg_sub (u f g : Ω → ℝ) :
    avg u (fun i => f i - g i) = avg u f - avg u g := by simp [avg,mul_sub,Finset.sum_sub_distrib]

lemma avg_left (u : Ω → ℝ) (a : ℝ) (f : Ω → ℝ) :
    avg u (fun i => a * f i) = a * avg u f := by
  simp only [avg,Finset.mul_sum,mul_left_comm a]

lemma avg_right (u : Ω → ℝ) (f : Ω → ℝ) (a : ℝ) :
    avg u (fun i => f i * a) = avg u f * a := by simp [avg,Finset.sum_mul,mul_assoc]

lemma avg_sum {α : Type*} (u : Ω → ℝ) (s : Finset α) (f : α → Ω → ℝ) :
    avg u (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, avg u (f j) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

@[simp] lemma avg_zero (u : Ω → ℝ) : avg u (fun _ => 0) = 0 := by simp [avg]

lemma UnitLaw.const (hu : UnitLaw u) (a : ℝ) : avg u (fun _ => a) = a := by
  simp [avg,← Finset.sum_mul,hu.prob]

lemma UnitLaw.nonneg (hu : UnitLaw u) {f : Ω → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg u f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hu.nn i) (h i)

lemma UnitLaw.mono (hu : UnitLaw u) {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : avg u f ≤ avg u g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hu.nn i)

lemma UnitLaw.zero (hu : UnitLaw u) {f : Ω → ℝ} (h : ∀ i, 0 ≤ f i)
    (hz : avg u f = 0) {i : Ω} (hi : u i ≠ 0) : f i = 0 :=
  (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hu.nn j) (h j))).mp hz i (Finset.mem_univ _))).resolve_left hi

def half (u v : Ω → ℝ) (i : Ω) := (u i + v i) / 2

lemma avg_half (u v f : Ω → ℝ) : avg (half u v) f = (avg u f + avg v f) / 2 := by
  unfold avg half
  simp only [div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib]

lemma UnitLaw.half (hu : UnitLaw u) (hv : UnitLaw v) :
    UnitLaw (Wire.half u v) := by
  constructor
  · intro i
    exact div_nonneg (add_nonneg (hu.nn _) (hv.nn _)) (by norm_num)
  · simp only [Wire.half,← Finset.sum_div,Finset.sum_add_distrib,hu.prob,hv.prob]; norm_num

lemma continuous_avg (f : Ω → ℝ) : Continuous (fun u => avg u f) := by
  unfold avg
  fun_prop

end Bulk.Wire
