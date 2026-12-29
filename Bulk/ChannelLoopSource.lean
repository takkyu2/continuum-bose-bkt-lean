module

public import Bulk.ChannelLoopMarks

/-! # Disintegration of the complete strip state at its initial point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.ChannelLoop
open MeasureTheory Finset
open scoped ENNReal Nat
open Chessboard RareArms
open BoseGas2D.Gas (links)
open BoseGas2D.Gas.LoopBounds
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {ν : Measure Space} [SigmaFinite ν] {m n i k r l : ℕ}
    {A : Ker μ} {F : S → S → ℝ≥0∞} {U V : ℝ≥0∞}


structure Source (μ : Measure S) (ν : Measure Space) where
  start : S → Space
  wt : S → Space → ℝ≥0∞
  mat : Ker ν
  point : Measurable start
  weight : Measurable (Function.uncurry wt)
  dis : ∀ y, ∀ F : Space → ℝ≥0∞, Measurable F →
    (∫⁻ X, wt X y * F (start X) ∂μ) = ∫⁻ x, mat.1 x y * F x ∂ν

namespace Source

variable (D : Source μ ν)

def kernel : Ker μ :=
  ⟨fun X Y => D.wt X (D.start Y),D.weight.comp
    (measurable_fst.prodMk (D.point.comp measurable_snd))⟩

omit [SigmaFinite μ] [SigmaFinite ν] in
lemma meas (X : S) : Measurable (D.wt X) := D.weight.comp (measurable_const.prodMk measurable_id)

omit [SigmaFinite ν] in
lemma kernel_one (X Y : S) : (line D.kernel 1).1 X Y = D.wt X (D.start Y) := rfl

lemma kernel_power (m : ℕ) (X Y : S) :
    (line D.kernel (m+2)).1 X Y =
      ∫⁻ z, D.wt X z * (Brook.run D.mat (m+1)).1 z (D.start Y) ∂ν := by
  induction m generalizing X with
  | zero =>
    refine Eq.trans (b:=∫⁻ Z, D.wt Z (D.start Y) * D.wt X (D.start Z) ∂μ)
      (lintegral_congr fun _ => mul_comm ..) ?_
    rw [D.dis _ _ (D.meas X)]
    exact lintegral_congr fun _ => mul_comm ..
  | succ m ih =>
    change (∫⁻ Z, D.wt X (D.start Z) * (line D.kernel (m+2)).1 Z Y ∂μ) = _
    let B := Brook.run D.mat (m+1)
    have hm (Z : S) : Measurable fun z => D.wt Z z * B.1 z (D.start Y) :=
      (D.meas Z).mul (B.measurable_comp measurable_id measurable_const)
    simp_rw [ih]
    have he (Z : S) : D.wt X (D.start Z) * (∫⁻ z, D.wt Z z * B.1 z (D.start Y) ∂ν) =
        ∫⁻ z, (D.wt Z z * D.wt X (D.start Z)) * B.1 z (D.start Y) ∂ν := by
      rw [← lintegral_const_mul _ (hm Z)]
      exact lintegral_congr fun _ => by ring
    rw [lintegral_congr he]
    have hma : Measurable fun p : S × Space =>
        D.wt p.1 p.2 * D.wt X (D.start p.1) * B.1 p.2 (D.start Y) :=
      (D.weight.mul ((D.meas X).comp (D.point.comp measurable_fst))).mul
        (B.measurable_comp measurable_snd measurable_const)
    rw [lintegral_lintegral_swap hma.aemeasurable]
    refine Eq.trans (b:=∫⁻ z, ∫⁻ u, D.wt X u * (D.mat.1 u z * B.1 z (D.start Y)) ∂ν ∂ν)
      (lintegral_congr fun z => ?_) ?_
    · have ht : Measurable fun Z => D.wt Z z * D.wt X (D.start Z) :=
        (D.weight.comp (measurable_id.prodMk measurable_const)).mul ((D.meas X).comp D.point)
      rw [lintegral_mul_const _ ht,D.dis _ _ (D.meas X)]
      erw [← lintegral_mul_const _ ((D.mat.measurable_comp measurable_id measurable_const).mul
        (D.meas X))]
      exact lintegral_congr fun _ => by simp only [Pi.mul_apply,id_eq];ring
    have hmb : Measurable fun p : Space × Space =>
        D.wt X p.2 * (D.mat.1 p.2 p.1 * B.1 p.1 (D.start Y)) :=
      ((D.meas X).comp measurable_snd).mul ((D.mat.measurable_comp measurable_snd
        measurable_fst).mul (B.measurable_comp measurable_fst measurable_const))
    rw [lintegral_lintegral_swap hmb.aemeasurable]
    exact lintegral_congr fun z =>
      lintegral_const_mul _ ((D.mat.measurable_comp measurable_const measurable_id).mul
        (B.measurable_comp measurable_id measurable_const))

end Source

end Bulk.ChannelLoop
