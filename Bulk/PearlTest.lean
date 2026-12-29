module

public import Bulk.CutFunctions

/-! # Two admissible perturbations of the first moment by a squared hinge -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pearl
open MeasureTheory Set Classical Half
open scoped ENNReal

variable {x y z t a b c ε η δ h d L T A : ℝ}


def hinge (z t : ℝ) := (excess z t)^2

def grad (z t : ℝ) := hinge z t + 2*t*excess z t

lemma remainder (hz : 0 ≤ z) (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ x*hinge z x - t*hinge z t - grad z t*(x-t) ∧
    x*hinge z x - t*hinge z t - grad z t*(x-t) ≤ 3*(x-t)^2 := by
  have h0 : 0 ≤ x*hinge z x := mul_nonneg hx.1 (sq_nonneg _)
  have h1 : x*hinge z x ≤ x*(x-z)^2 := by
    apply mul_le_mul_of_nonneg_left _ hx.1
    unfold hinge excess
    rcases le_total x z with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_right (sub_nonneg.mpr h)]
  rcases le_total t z with h|h
  · rw [grad,show hinge z t = 0 by simp [hinge,excess,h],
      show excess z t = 0 by simp [excess,h]]
    have hu : excess z x ≤ |x-t| := max_le (abs_nonneg _) ((sub_le_sub_left h _).trans (le_abs_self _))
    have he := pow_le_pow_left₀ (show 0 ≤ excess z x from le_max_left _ _) hu 2
    rw [sq_abs] at he
    have hu' : x*hinge z x ≤ (x-t)^2 :=
      (mul_le_of_le_one_left (sq_nonneg _) hx.2).trans he
    constructor <;> linarith [sq_nonneg (x-t)]
  rw [grad,show hinge z t = (t-z)^2 by unfold hinge excess; rw [max_eq_right (sub_nonneg.mpr h)],
    show excess z t = t-z from max_eq_right (sub_nonneg.mpr h)]
  constructor
  · rcases le_total x z with h'|h'
    · have h2 := mul_nonneg (sq_nonneg (t-z)) (sub_nonneg.mpr (h'.trans h))
      have h3 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr h))
        (show 0 ≤ t+z-2*x by linarith)
      linarith
    rw [show hinge z x = (x-z)^2 by unfold hinge excess; rw [max_eq_right (sub_nonneg.mpr h')]]
    linarith [mul_nonneg (sq_nonneg (x-t)) (show 0 ≤ x+2*t-2*z by linarith [hx.1])]
  linarith [mul_nonneg (sq_nonneg (x-t)) (show 0 ≤ 3-x-2*t+2*z by linarith [hx.2,ht.2])]

def test (z c t : ℝ) := (1/2)*t + c*hinge z t

lemma tangent (hz : 0 ≤ z) (hc : -1/8 ≤ c) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    t*test z c t + (t+c*grad z t)*(x-t) ≤ x*test z c x := by
  obtain ⟨h0,h1⟩ := remainder hz ht hx
  have h2 := mul_le_mul_of_nonneg_right hc h0
  unfold test
  linarith only [h2,h1,sq_nonneg (x-t)]

lemma test_convex (hz : 0 ≤ z) (hc : -1/8 ≤ c) :
    ConvexOn ℝ (Icc 0 1) (fun t => t * test z c t) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have ht := (convex_Icc (𝕜:=ℝ) (0:ℝ) 1) hx hy ha hb hab
  simp only [smul_eq_mul] at ht ⊢
  let t := a*x+b*y
  change t*test z c t ≤ _
  have h1 := mul_le_mul_of_nonneg_left (tangent hz hc ht hx) ha
  have h2 := mul_le_mul_of_nonneg_left (tangent hz hc ht hy) hb
  change a*(t*test z c t + (t+c*grad z t)*(x-t)) ≤ _ at h1
  change b*(t*test z c t + (t+c*grad z t)*(y-t)) ≤ _ at h2
  have he : a*(x-t)+b*(y-t) = 0 := by
    calc
      _ = a*x+b*y-(a+b)*t := by ring
      _ = 0 := by rw [hab,one_mul];exact sub_self t
  linarith only [h1,h2,congrArg (fun s => s * (t*test z c t)) hab,
    congrArg (fun s => s * (t+c*grad z t)) he]

lemma test_probe (hz : 0 ≤ z) (hc : -1/8 ≤ c) (hc' : c ≤ 1/8) : Probe (test z c) := by
  refine ⟨by simp [test,hinge,excess,hz],?_⟩
  intro x y hx h hy
  obtain ⟨h0,h1⟩ := (excess_probe hz).slope hx h hy
  have he : excess z y + excess z x ≤ 2 :=
    add_le_add (max_le zero_le_one (by linarith)) (max_le zero_le_one (by linarith)) |>.trans
      (by norm_num)
  have h2 : 0 ≤ hinge z y-hinge z x :=
    sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left _ _) (sub_nonneg.mp h0) _)
  have h3 : hinge z y-hinge z x ≤ (y-x)*2 := by
    unfold hinge
    linarith only [mul_le_mul h1 he (add_nonneg (le_max_left _ _) (le_max_left _ _)) (sub_nonneg.mpr h)]
  unfold test
  constructor <;> linarith only [h,h3,mul_le_mul_of_nonneg_right hc h2,
    mul_le_mul_of_nonneg_right hc' h2]

end Bulk.Pearl
