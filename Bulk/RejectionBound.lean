module

public import Bulk.RejectionChart

/-! # Simultaneous rejection in the original canonical density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rejection
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}
open Hearth Gauge
variable {V₁ V₂ : Finset Space} {ξ : ℝ}


variable {U₀ V₀ : Paths n j → Prop}

lemma Comparison.slice (H₀ : Comparison L h r s H b D ε k W I G π U₀ V₀)
    (F : Kiln.Plan ha v C R L h r s A H (b/3) M (capacity D) ε ξ q)
    (hd : 0 ≤ D) (hr : r ≤ L) (l : ℕ) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (A₁ : G → Space) :
    (∫⁻ N, restrict v L h l π U₀ (fill ha e Z A₁ N) ∂Measure.pi fun _ => volumeRow L a) ≤
      ENNReal.ofReal (2*ξ)^G.card *
        ∫⁻ N, restrict v L h l π V₀ (fill ha e Z A₁ N) ∂Measure.pi fun _ => volumeRow L a := by
  by_cases he : ∃ N, U₀ (fill ha e Z A₁ N)
  · obtain ⟨N,hN⟩ := he
    have hp := view ha e Z A₁ N
    have hx := H₀.top _ hN
    have hg := H₀.rows _ hN
    have he := Hearth.valid F.toFit hr (by linarith [F.sep] : 0 < b) hd hp hx.1 (hx.2 G hg) hg
      π (hp.legal hg)
    rw [head_first] at he
    let Y₀ := last G (endAt σ k (Depot.head σ k G Z A₁)) π
    have hw := Depot.weight_meas F.toFit l Z A₁ Y₀
    have hm := (dirty_meas L h r ε (origins I (fill ha e Z A₁ N))
      (terminals k I π (fill ha e Z A₁ N)) A₁ Y₀ (k+1) j).preimage (group_meas ha A₁)
    have ht : Measurable (fun Q : G → Vec Space a =>
        if dirty L h r ε (origins I (fill ha e Z A₁ N)) (terminals k I π (fill ha e Z A₁ N))
          A₁ Y₀ (group ha A₁ Q) then Depot.weight ha v L h r l Z A₁ Y₀ Q else 0) :=
      Measurable.ite hm hw measurable_const
    refine le_trans (lintegral_mono (H₀.numerator ha e Z A₁ hp hN v l))
      (le_trans ?_ (mul_le_mul_right
        (lintegral_mono (H₀.denominator ha e Z A₁ hp hN F.step v l)) _))
    rw [lintegral_const_mul _ ht,
      lintegral_const_mul _ hw,mul_left_comm (ENNReal.ofReal (2*ξ)^G.card)]
    have hi := Rejection.integral F he l
    rw [Fintype.card_coe] at hi
    exact mul_le_mul_right hi _
  push Not at he
  simp only [restrict,ite_eq_right (he _),lintegral_zero,zero_le]

theorem Comparison.bound (H₀ : Comparison L h r s H b D ε k W I G π U₀ V₀)
    (F : Kiln.Plan ha v C R L h r s A H (b/3) M (capacity D) ε ξ q)
    (hd : 0 ≤ D) (hr : r ≤ L) (l : ℕ)
    (hu : MeasurableSet {P | U₀ P}) (hw : MeasurableSet {P | V₀ P}) :
    (∫⁻ P, restrict v L h l π U₀ P ∂Law L n j) ≤
      ENNReal.ofReal (2*ξ)^G.card * ∫⁻ P, restrict v L h l π V₀ P ∂Law L n j := by
  by_cases h₁ : ∃ P, U₀ P
  · obtain ⟨P,hP⟩ := h₁
    have he : Aligned k W G π π := ⟨(H₀.rows _ hP).sub, fun _ _ => rfl⟩
    rw [Side.chart ha L (F:=fun τ => restrict v L h l τ U₀) (restrict_meas F.meas _ _ _ _ hu) he,
      Side.chart ha L (F:=fun τ => restrict v L h l τ V₀) (restrict_meas F.meas _ _ _ _ hw) he,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun Z => ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun A₁ => ?_
    simp only [Side.inner,dite_eq_left he]
    exact H₀.slice F hd hr l he Z A₁
  push Not at h₁
  simp only [restrict,ite_eq_right (h₁ _),lintegral_zero,zero_le]

end Bulk.Rejection
