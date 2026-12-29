module

public import Bulk.RibbonLoss
public import Bulk.CutJensen
public import Bulk.CutIntegral

/-! # Average a test over the sampled labels, grouped by whole permutation cycles -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Ribbon

open Wire Half
open BoseGas2D.Gas (orbit)
open BoseGas2D.Gas.Tag (mem)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (π : Perm ι)
  (A : Finset ι) (m : ℕ) {f : ℝ → ℝ}

def classes (π : Perm ι) := univ.image (orbit π)

lemma fiber {C : Finset ι} (hc : C ∈ classes π) :
    A.filter (fun i => orbit π i = C) = C ∩ A := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  have h := orbit_fiber π (orbit π i) i rfl
  conv => rhs; lhs; rw [← h]
  ext x
  simp [and_comm]

lemma inside_class {C : Finset ι} (hc : C ∈ classes π) {i : ι} (hi : i ∈ C) :
    orbit π i = C := by
  have h := fiber π univ hc
  rw [inter_univ] at h
  rw [← h] at hi
  exact (mem_filter.mp hi).2

lemma group (F : Finset ι → ℝ) :
    ∑ i ∈ A, F (orbit π i) =
    ∑ C ∈ classes π, ((C ∩ A).card:ℝ) * F C := by
  rw [← sum_fiberwise_of_maps_to (t:=classes π) (g:=orbit π)
    (fun i _ => mem_image_of_mem _ (mem_univ i))]
  refine sum_congr rfl fun C hc => ?_
  rw [sum_congr rfl (g:=fun _ => F C)
    (fun i hi => congrArg F (mem_filter.mp hi).2),fiber π A hc,sum_const,nsmul_eq_mul]

lemma rate_sum [Nonempty ι] : ∑ C ∈ classes π, rate C = 1 := by
  have h := group π univ (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,inter_univ] at h
  simp only [rate,← sum_div,← h,div_self (by positivity : (Fintype.card ι:ℝ) ≠ 0)]

def panel (f : ℝ → ℝ) (π : Perm ι) (A : Finset ι) (m : ℕ) :=
  ∑ i ∈ A, f (share (orbit π i) A m)

lemma panel_sum (f : ℝ → ℝ) :
    panel f π A m / m = ∑ C ∈ classes π, share C A m * f (share C A m) := by
  rw [panel,group π A (fun C => f (share C A m)),sum_div]
  exact sum_congr rfl fun C _ => by unfold share; ring

lemma full_sum (f : ℝ → ℝ) :
    (∑ i, f (rate (orbit π i))) / Fintype.card ι =
      ∑ C ∈ classes π, rate C * f (rate C) := by
  simpa only [panel,share,inter_univ,rate] using panel_sum π univ (Fintype.card ι) f

lemma slope_bound (hf : Probe f) {x y u : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hu : 0 ≤ u) (he : x-y ≤ u) : x * f x ≤ y * f y + 2*u := by
  have h₁ := hf.nonnegative hx.1 hx.2
  have h₂ := hf.nonnegative hy.1 hy.2
  rcases le_total x y with h|h
  · exact (mul_le_mul h (hf.monotone hx hy h) h₁ hy.1).trans (le_add_of_nonneg_right (by positivity))
  have h₃ := (hf.slope (x:=0) le_rfl hy.1 hy.2).2
  rw [hf.zero] at h₃
  have h₄ := hf.slope hy.1 h hx.2
  nlinarith [mul_le_of_le_one_left h₄.1 hx.2,
    mul_le_of_le_one_right (sub_nonneg.mpr h) (show f y ≤ 1 by linarith [hy.2])]

end Bulk.Ribbon
