module

public import Bulk.ChannelLoopTrace

/-! # Removing marked arcs without any normalization by a small kernel -/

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

namespace Source

variable (D : Source μ ν) {E C : ℝ≥0∞}


def weightSum (X : S) := ∫⁻ z, D.wt X z ∂ν

omit [SigmaFinite μ] in
lemma weightSum_meas : Measurable D.weightSum := D.weight.lintegral_prod_right'

lemma one (h : Mooring.Control D.mat C E) (hr : 6 ≤ r) (hn : 2 ≤ n) (hn' : n ≤ 2*r)
    (hm : 2*r ≤ n+1) (X Y : S) :
    (line D.kernel n).1 X Y ≤ D.weightSum X * (E*C^11*Brook.zed D.mat r) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  rw [D.kernel_power,weightSum,← lintegral_mul_const _ (D.meas X)]
  exact lintegral_mono fun y => mul_le_mul_right (h.one hr (by omega) (by omega) _ _) _

lemma two (h : Mooring.Control D.mat C E) (hr : 6 ≤ r)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (he : n+m = 2*r) (X Y : S) :
    (line D.kernel n).1 X Y * (line D.kernel m).1 Y X ≤
      D.weightSum X * D.weightSum Y * (E^2*C^11*Brook.zed D.mat r) := by
  obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l, m = l+2 := ⟨m-2,by omega⟩
  have ht (Z W : S) (k : ℕ) :
      Measurable fun z => D.wt Z z * (Brook.run D.mat k).1 z (D.start W) :=
    (D.meas Z).mul ((Brook.run _ _).measurable_comp measurable_id measurable_const)
  erw [D.kernel_power,D.kernel_power,← lintegral_mul_const _ (ht X Y _),weightSum,
    ← lintegral_mul_const _ (D.meas X),← lintegral_mul_const _ ((D.meas X).mul measurable_const)]
  refine lintegral_mono fun y => ?_
  simp only [Pi.mul_apply]
  erw [← lintegral_const_mul _ (ht Y X _),weightSum,
    ← lintegral_const_mul _ (D.meas Y),← lintegral_mul_const _ (measurable_const.mul (D.meas Y))]
  refine lintegral_mono fun z => ?_
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm]
  exact mul_le_mul_right (h.two hr (by omega) _ _ _ _) _

lemma one_marked (h : Mooring.Control D.mat C E) (hr : 6 ≤ r) (hn : n+1 = 2*r)
    (a : Fin (n+1)) {F : S → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ X, D.law (n+1) X * F (X a) ∂Measure.pi fun _ => μ) ≤
      (∫⁻ x, D.weightSum x * F x ∂μ) * (E*C^11*Brook.zed D.mat r) := by
  unfold law
  erw [one_mark D.kernel a hf,← lintegral_mul_const _ (D.weightSum_meas.mul hf)]
  refine lintegral_mono fun x => ?_
  exact (mul_le_mul_right (D.one h hr (by omega) hn.le (by omega) _ _) _).trans_eq
    (by simp only [Pi.mul_apply];ring)

end Source

end Bulk.ChannelLoop
