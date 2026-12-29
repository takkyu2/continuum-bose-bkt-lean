module

public import Bulk.BatchDisk

/-! # Invariant complex tests and Fourier contraction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s : X → ℝ}
  {g : X → ℂ} {p : ℝ}

def Still {Y : Type} (R : X → X → Prop) (g : X → Y) := ∀ x y, R x y → g y = g x

structure Probe (R : X → X → Prop) (g : X → ℂ) : Prop where
  meas : Measurable g
  still : Still R g
  small : ∀ x, ‖g x‖ ≤ 1

structure Weight (d : X → ℝ) : Prop where
  meas : Measurable d
  nn : ∀ x, 0 ≤ d x
  int : Integrable d

def signal (s : X → ℝ) (g : X → ℂ) (x : X) := wave (s x)*g x

def flow (d s : X → ℝ) (g : X → ℂ) := ∫ x, (d x : ℂ) * signal s g x

def Damp (R : X → X → Prop) (d s : X → ℝ) (p : ℝ) :=
  ∀ g, Probe R g → ‖flow d s g‖ ≤ p * ∫ x, d x

lemma Weight.flow_int (hd : Weight d) (hs : Measurable s) (hg : Probe R g) :
    Integrable (fun x => (d x : ℂ) * signal s g x) := by
  have hm : Measurable fun x => (d x : ℂ) * signal s g x :=
    hd.meas.complex_ofReal.mul ((wave_continuous.measurable.comp hs).mul hg.meas)
  refine hd.int.mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  simp only [signal,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd.nn x),
    norm_wave, one_mul]
  exact mul_le_of_le_one_right (hd.nn x) (hg.small x)

lemma Weight.weak (hd : Weight d) (R : X → X → Prop) (s : X → ℝ) : Damp R d s 1 := by
  intro g hg
  rw [one_mul]
  refine norm_integral_le_of_norm_le hd.int (Filter.Eventually.of_forall fun x => ?_)
  simp only [signal,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd.nn x),
    norm_wave,one_mul]
  exact mul_le_of_le_one_right (hd.nn x) (hg.small x)

lemma Probe.rotate (hg : Probe R g) (a : ℝ) : Probe R (fun x => g x*wave a) :=
  ⟨hg.meas.mul_const _,fun x y h => by rw [hg.still x y h],fun x => by
    rw [norm_mul,norm_wave,mul_one];exact hg.small x⟩

lemma flow_rotate (d s : X → ℝ) (g : X → ℂ) (a : ℝ) :
    flow d s (fun x => g x*wave a) = flow d s g * wave a := by
  unfold flow signal
  rw [← integral_mul_const]
  simp_rw [mul_assoc]

lemma damp_of_re (h : ∀ g, Probe R g → (flow d s g).re ≤ p * ∫ x, d x) :
    Damp R d s p := by
  intro g hg
  have he := h _ (hg.rotate (-best (flow d s g)))
  rw [flow_rotate,best_eq,Complex.ofReal_re] at he
  exact he

end Bulk.Batch
