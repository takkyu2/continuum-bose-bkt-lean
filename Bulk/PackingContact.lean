module

public import Bulk.PackingImages

/-! # Convolving the periodized repulsion with all endpoint heat kernels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

def spread (v : Space → ℝ≥0∞) (L t : ℝ) (a x : Space) :=
  ∫⁻ y, ENNReal.ofReal (heat t (y-a))*pairValue v L (y-x)

lemma spread_eq (hv : IsRepulsive v) (L t : ℝ) (a x : Space) :
    spread v L t a x =
      ∫⁻ z, (∑' u, ENNReal.ofReal (heat t (z+x-(a+period L u)))) * v z := by
  have hm (u : Fin 3 → ℤ) : Measurable fun y : Space =>
      ENNReal.ofReal (heat t (y-a))*v (y-x+period L u) :=
    (((Unfold.measurable_heat t).comp (by fun_prop)).ennreal_ofReal).mul (hv.measurable.comp (by fun_prop))
  have hn (u : Fin 3 → ℤ) : Measurable fun z : Space =>
      ENNReal.ofReal (heat t (z+x-(a+period L u)))*v z :=
    (((Unfold.measurable_heat t).comp (by fun_prop)).ennreal_ofReal).mul hv.measurable
  unfold spread
  simp_rw [pairValue_eq hv.even,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun u => (hm u).aemeasurable,
    lintegral_tsum fun u => (hn u).aemeasurable]
  refine tsum_congr fun u => ?_
  rw [← lintegral_add_left_eq_self _ (x-period L u)]
  refine lintegral_congr fun z => ?_
  rw [show x-period L u+z-a = z+x-(a+period L u) by abel,
    show x-period L u+z-x+period L u=z by abel]

lemma spread_sum (hv : IsRepulsive v) (hL : 2 < L) (ht : 0 < t) (hr : 0 < r)
    (htr : r ≤ √t) (hr1 : r ≤ 1) (hrζ : 2*r ≤ ζ) (e : ι → Space)
    (S : Finset ι) (hsep : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ζ < torusNorm L (e i - e k)) (x : Space) :
    ∑ i ∈ S, spread v L t (e i) x ≤ ENNReal.ofReal (K / r^3 * strength v) := by
  have hk := K_pos
  simp_rw [spread_eq hv]
  have hm (i) : Measurable fun z : Space =>
      (∑' u, ENNReal.ofReal (heat t (z+x-(e i+period L u)))) * v z := by
    exact (Measurable.tsum fun u => ((Unfold.measurable_heat t).comp
      (by fun_prop)).ennreal_ofReal).mul hv.measurable
  rw [← lintegral_finsetSum S (fun i _ => hm i),
    ENNReal.ofReal_mul (by positivity),strength,ENNReal.ofReal_toReal (finite_strength hv),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← Finset.sum_mul,← Finset.sum_attach]
  refine mul_le_mul' ?_ le_rfl
  exact translated hL ht hr htr hr1 hrζ (fun i : S => e i)
    (fun i j hij => hsep i i.2 j j.2 (fun he => hij (Subtype.ext he))) (z+x)

end Bulk.Packing
