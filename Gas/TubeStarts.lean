-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- The product decomposition adapts UnfoldLegs to one fixed starting point.
module

public import Gas.TubePacking
import BoseGas2D.Gas.SurviveIntegral

/-! # Disintegrating the open path by all its starting points -/

@[expose] public section
noncomputable section
open MeasureTheory Set Equiv
open scoped ENNReal

namespace BoseGas2D.Gas.Tube
open LoopChain Bath Unfold

variable {j k : ℕ}

abbrev initial (x : Plane) (L : ℝ) : Fin (k+1) → Measure Plane :=
  mark (Measure.dirac x) (volume.restrict (cell L)) 0

abbrev marked (x : Plane) (L : ℝ) (j : ℕ) : Fin (k+1) → Measure (Leg j) :=
  mark (startLegs x j) (planeLegs L j) 0

lemma cons_push (x : Plane) (L : ℝ) (j : ℕ) (i : Fin (k+1)) :
    MeasurePreserving (fun p : Plane × (Fin j → Plane) => (Fin.cons p.1 p.2 : Leg j))
      ((initial x L i).prod volume) (marked x L j i) := by
  by_cases hi : i = 0
  · have h := measurePreserving_cons (fun s : Fin (j+1) =>
      if s = 0 then Measure.dirac x else (volume : Measure Plane))
    simpa [initial,marked,mark,hi,startLegs,volume_pi] using h
  · simpa [initial,marked,mark,hi] using measurePreserving_planeLegs L j

theorem starts (x : Plane) (L : ℝ) {F : Paths j (k+1) → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ v, F v ∂Measure.pi (marked x L j)) =
      ∫⁻ X, ∫⁻ v, F v ∂(Measure.pi fun i => startLegs (X i) j) ∂Measure.pi (initial x L) := by
  let ν := fun _ : Fin (k+1) => (volume : Measure (Fin j → Plane))
  have h₁ := measurePreserving_pi (fun i : Fin (k+1) => (initial x L i).prod (ν i))
    (marked x L j) (cons_push x L j)
  have h₂ := (measurePreserving_arrowProdEquivProdArrow Plane (Fin j → Plane) (Fin (k+1))
    (initial x L) ν).symm
  have h₃ := h₁.comp h₂
  have hg := hm.comp h₃.measurable
  rw [← h₃.lintegral_comp hm]
  refine (lintegral_prod _ hg.aemeasurable).trans ?_
  refine lintegral_congr fun X => ?_
  rw [Survive.lintegral_pi_startLegs X j hm]
  rfl

lemma ae_initial (x : Plane) (L : ℝ) :
    ∀ᵐ X ∂Measure.pi (initial (k := k) x L), X 0 = x := by
  have h : ∀ᵐ y ∂initial (k := k) x L 0, y = x := by simp [initial,mark]
  exact (Measure.tendsto_eval_ae_ae (μ := initial (k := k) x L) (i := 0)).eventually h

lemma ae_pinned (j : ℕ) (X : Fin k → Plane) :
    ∀ᵐ v ∂Measure.pi (fun i => startLegs (X i) j), ∀ i, v i 0 = X i := by
  exact ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun a => startLegs (X a) j)
    (i := i)).eventually (DefectBound.ae_startLegs _ _)

lemma close_ring (L : ℝ) {F : Paths j (k+1) → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ v, F v ∂Measure.pi fun _ => planeLegs L j) =
      ∫⁻ x in cell L, ∫⁻ v, F v ∂Measure.pi (marked x L j) := by
  let g := fun w : Leg j => ∫⁻ v : Paths j k, F (Fin.cons w v) ∂Measure.pi fun _ => planeLegs L j
  have hg : Measurable g :=
    (Measurable.lintegral_prod_right' (f := fun p : Leg j × Paths j k => F (Fin.cons p.1 p.2))
      (hm.comp (measurable_cons measurable_fst measurable_snd)))
  rw [lintegral_pi_cons _ hm,lintegral_planeLegs L j hg]
  refine lintegral_congr fun x => ?_
  exact (lintegral_startLegs x j hg).symm.trans (lintegral_cons _ _ _ hm)

end BoseGas2D.Gas.Tube
