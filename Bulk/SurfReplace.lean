module

public import Bulk.SurfSymm

/-! # Replacing a single coordinate under the symmetrized trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

lemma replace_law {S : Type*} [MeasurableSpace S] (μ ν : Measure S)
    [SigmaFinite μ] [IsProbabilityMeasure ν]
    {M : (Fin (n+1) → S) → (Fin (n+1) → S) → ℝ≥0∞} (hm : Measurable (Function.uncurry M)) :
    (∫⁻ X, ∫⁻ Y, M X (mix {0} X Y) ∂law ν (Fin (n+1)) ∂law μ (Fin (n+1))) =
      ∫⁻ x, ∫⁻ y, ∫⁻ X, M (Fin.cons x X) (Fin.cons y X) ∂law μ (Fin n) ∂ν ∂μ := by
  have hh : Measurable fun X : Fin (n+1) → S =>
      ∫⁻ Y, M X (mix {0} X Y) ∂law ν (Fin (n+1)) :=
    (hm.comp (measurable_fst.prodMk (mix_meas {0} measurable_fst measurable_snd))).lintegral_prod_right'
  rw [Unfold.lintegral_pi_cons (fun _ => μ) hh]
  refine lintegral_congr fun x => ?_
  have he (X : Fin n → S) (Y : Fin (n+1) → S) :
      mix {0} (Fin.cons x X) Y = Fin.cons (Y 0) X := by
    funext i; cases i using Fin.cases <;> simp [mix]
  have hw : Measurable fun p : (Fin n → S) × S =>
      M (Fin.cons x p.1) (Fin.cons p.2 p.1) :=
    hm.comp ((Unfold.measurable_cons measurable_const measurable_fst).prodMk
      (Unfold.measurable_cons measurable_snd measurable_fst))
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ:=law μ (Fin n)) (ν:=ν) hw.aemeasurable)
  refine lintegral_congr fun X => ?_
  simp_rw [he]
  have h : Measurable fun y => M (Fin.cons x X) (Fin.cons y X) := hw.comp measurable_prodMk_left
  exact (measurePreserving_eval (fun _ : Fin (n+1) => ν) 0).lintegral_comp h

lemma replace_zero (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    coeff v L T (n+1) {0} = ((n+1)! : ℝ≥0∞)⁻¹ *
      ∫⁻ x in cell L, ∫⁻ y, reduced v L (1/T) n x y ∂flat L := by
  letI := flat_prob hL
  unfold coeff reduced cellVol
  simp_rw [Unfold.restrict_cell_pi]
  exact congrArg (((n+1)! : ℝ≥0∞)⁻¹ * ·)
    (replace_law (Half.box L) (flat L) (measurable_symHeat hv hL (one_div_pos.mpr hT)))

end Bulk.Surf
