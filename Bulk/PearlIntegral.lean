module

public import Bulk.PearlTest
public import Bulk.CutUpper

/-! # Saturation of the moment bound forces uniform estimates on squared hinges -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pearl
open MeasureTheory Set Classical Half
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {n : ℕ} {x y z t a b c ε η δ h d L T A : ℝ}


lemma hinge_integral (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∫ t in (0:ℝ)..1, hinge z t) = (1-z)^3/3 := by
  have hc : Continuous (hinge z) := by unfold hinge excess; fun_prop
  have h₁ : (∫ t in (0:ℝ)..z, hinge z t) = ∫ _ in (0:ℝ)..z, (0:ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hz] at ht
    simp [hinge,excess,ht.2]
  have h₂ : (∫ t in z..1, hinge z t) = ∫ t in z..1, (t-z)^2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hz'] at ht
    unfold hinge excess
    rw [max_eq_right (sub_nonneg.mpr ht.1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 z) (hc.intervalIntegrable z 1),h₁,h₂,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^2),integral_pow,
    intervalIntegral.integral_const]
  norm_num

lemma test_integral (hz : 0 ≤ z) (hz' : z ≤ 1) (c : ℝ) :
    (∫ t in (0:ℝ)..1, test z c t) = 1/4+c*((1-z)^3/3) := by
  unfold test
  have hc : Continuous (hinge z) := by unfold hinge excess; fun_prop
  rw [intervalIntegral.integral_add
    ((show Continuous (fun t : ℝ => (1/2:ℝ)*t) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t => c*hinge z t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,
    hinge_integral hz hz']
  ring

def mean (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  tagMean v L T n (fun k => f (k/((n+1:ℕ):ℝ)))

lemma mean_add (f g : ℝ → ℝ) :
    mean v L T n (fun t => f t + g t) = mean v L T n f + mean v L T n g :=
  Tag.add _ _ _ _ _

lemma mean_scale (c : ℝ) (f : ℝ → ℝ) :
    mean v L T n (fun t => c*f t) = c*mean v L T n f :=
  Tag.scale _ _ _ _ _

lemma mean_mono (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {f g : ℝ → ℝ} (hfg : ∀ x, f x ≤ g x) :
    mean v L T n f ≤ mean v L T n g :=
  Tag.mono hv hL hT (fun _ => hfg _)

lemma mean_const (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (c : ℝ) :
    mean v L T n (fun _ => c) = c := Tag.mean_const hv hL hT _ c

def Dominated (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (δ : ℝ) :=
  ∀ f : ℝ → ℝ, Probe f → ConvexOn ℝ (Icc 0 1) (fun t => t * f t) →
    mean v L T n f ≤ (∫ t in (0:ℝ)..1, f t) + δ

lemma squared_error (h : Dominated v L T n δ)
    (hl : 1/2-δ ≤ mean v L T n (fun t => t)) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |mean v L T n (hinge z) - (1-z)^3/3| ≤ 12*δ := by
  have aux (c : ℝ) (hc : -1/8 ≤ c) (hc' : c ≤ 1/8) :
      1/2 * mean v L T n (fun t => t) + c*mean v L T n (hinge z) ≤
        1/4+c*((1-z)^3/3) + δ := by
    have hh := h _ (test_probe hz hc hc') (test_convex hz hc)
    rw [test_integral hz hz'] at hh
    rw [← mean_scale,← mean_scale,← mean_add]
    exact hh
  exact abs_le.mpr ⟨by linarith [aux (-1/8) le_rfl (by norm_num)],
    by linarith [aux (1/8) (by norm_num) le_rfl]⟩

end Bulk.Pearl
