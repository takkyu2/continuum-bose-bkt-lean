module

public import Bulk.BatchFlow

/-! # Reduction of the closed unit disk to prediction on the circle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s : X → ℝ}
  {g : X → ℂ} {p : ℝ}

lemma Probe.lead (hg : Probe R g) : Probe R (fun x => Batch.lead (g x)) :=
  ⟨meas_lead.comp hg.meas,fun x y h => by rw [hg.still x y h],
    fun x => (norm_lead (hg.small x)).le⟩

lemma Probe.trail (hg : Probe R g) : Probe R (fun x => Batch.trail (g x)) :=
  ⟨meas_trail.comp hg.meas,fun x y h => by rw [hg.still x y h],
    fun x => (norm_trail (hg.small x)).le⟩

lemma Weight.disk (hd : Weight d) (hs : Measurable s) (hg : Probe R g) :
    flow d s (fun x => lead (g x)) + flow d s (fun x => trail (g x)) =
      flow d s g + flow d s g := by
  unfold flow
  rw [← integral_add (hd.flow_int hs hg.lead) (hd.flow_int hs hg.trail),
    ← integral_add (hd.flow_int hs hg) (hd.flow_int hs hg)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [signal,← mul_add,split_disk]

lemma damp_of_circle (hd : Weight d) (hs : Measurable s)
    (h : ∀ f : X → ℝ, Measurable f → Still R f →
      (flow d s (fun x => wave (-f x))).re ≤ p * ∫ x, d x) :
    Damp R d s p := by
  have hu (g) (hg : Probe R g) (hu : ∀ x, ‖g x‖ = 1) :
      (flow d s g).re ≤ p * ∫ x, d x := by
    have he : (fun x => wave (- -best (g x))) = g := by
      funext x
      simpa [hu x] using phase (g x)
    rw [← he]
    exact h (fun x => -best (g x)) (best_measurable.comp hg.meas).neg
      (fun x y h => by simp only [hg.still x y h])
  apply damp_of_re
  intro g hg
  have ht := congrArg Complex.re (hd.disk hs hg)
  rw [Complex.add_re,Complex.add_re] at ht
  linarith only [ht,hu _ hg.lead (fun x => norm_lead (hg.small x)),
    hu _ hg.trail (fun x => norm_trail (hg.small x))]

end Bulk.Batch
