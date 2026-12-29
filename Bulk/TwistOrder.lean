module

public import Mathlib

/-! # Curvature bounds from a quadratic comparison on a neighborhood -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical
open scoped ENNReal



open Filter Topology Set

theorem bound_min {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf' : DifferentiableAt ℝ (deriv f) 0)
    (hc : deriv f 0 = 0) (h : ∀ᶠ x in 𝓝 (0:ℝ), f 0 ≤ f x) :
    0 ≤ iteratedDeriv 2 f 0 := by
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  by_contra! hn
  have hs := hasDerivAt_iff_tendsto_slope.mp hf'.hasDerivAt
  have hs' : ∀ᶠ x in 𝓝[>] (0:ℝ), slope (deriv f) 0 x < 0 :=
    (hs.eventually (gt_mem_nhds hn)).filter_mono
      (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
  obtain ⟨u,hu,hsu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs'
  obtain ⟨x,hx,h1,h2⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).and
    (Ioo_mem_nhdsGT hu)).exists
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope f (deriv f) h1
    hf.continuous.continuousOn (fun t _ => (hf t).hasDerivAt)
  have he' : slope (deriv f) 0 c < 0 := hsu ⟨hc'.1,hc'.2.trans h2⟩
  rw [slope_def_field,hc,sub_zero,sub_zero,he,sub_zero] at he'
  exact (div_nonneg (div_nonneg (sub_nonneg.mpr hx) h1.le) hc'.1.le).not_gt he'

theorem bound_order {f g : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : DifferentiableAt ℝ (deriv f) 0) (hg : Differentiable ℝ g)
    (hg' : DifferentiableAt ℝ (deriv g) 0) (hc : deriv f 0 = deriv g 0)
    (h : ∀ᶠ x in 𝓝 (0:ℝ), f x - f 0 ≤ g x - g 0) :
    iteratedDeriv 2 f 0 ≤ iteratedDeriv 2 g 0 := by
  have he : deriv (g - f) = deriv g - deriv f :=
    funext (fun x => ((hg x).hasDerivAt.sub (hf x).hasDerivAt).deriv)
  have hn := bound_min (hg.sub hf) (by rw [he]; exact hg'.sub hf')
    (by rw [he,Pi.sub_apply,hc,sub_self]) (h.mono fun x hx => by simp only [Pi.sub_apply];linarith)
  rw [iteratedDeriv_succ,iteratedDeriv_one,he,deriv_sub hg' hf'] at hn
  simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero,sub_nonneg] using hn

end Bulk.Vector
