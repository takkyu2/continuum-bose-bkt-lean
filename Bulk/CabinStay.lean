module

public import Bulk.CabinRoom

/-! # The mass lost by confining a string -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)


lemma first_inside (ha : a+1 = (k+1)*(j+1)) (L h r : ℝ) (x y : Space) :
    free ha L h x y Set.univ ≤ room ha L h r x y Set.univ + bridge (j:=a) L h x y (out L r y) := by
  let S : Set (Paths (k+1) j) := {P | Inside L r x P}
  let f : Paths (k+1) j → ℝ≥0∞ := S.indicator 1
  have hs : MeasurableSet S := inside_meas measurable_const measurable_id _ _
  have hf : Measurable f := measurable_const.indicator hs
  have hm : room ha L h r x y Set.univ = ∫⁻ P, f P ∂free ha L h x y := by
    unfold f;rw [lintegral_indicator hs];exact (lintegral_one (μ:=room ha L h r x y)).symm
  have ht := free_eq ha L h x y (F:=fun _ => 1) measurable_const
  rw [lintegral_one] at ht
  have hu : Measurable (out (j:=a) L r y) := out_meas measurable_const measurable_id _ _
  have hw : Measurable fun w => f (blocks ha w) := hf.comp (blocks_meas ha)
  rw [ht,hm,free_eq ha L h x y hf]
  unfold bridge
  rw [← lintegral_add_left (by fun_prop),Canal.start _ _ (by fun_prop),Canal.start _ _ (by fun_prop)]
  refine lintegral_mono fun w => ?_
  rw [← mul_add]
  apply mul_le_mul_right
  let W : Leg a := Fin.cons x w
  by_cases he : blocks ha W ∈ S
  · exact le_add_right (le_of_eq (Set.indicator_of_mem he (1 : Paths (k+1) j → ℝ≥0∞)).symm)
  have he' : Escapes L r (blocks ha W) y := by
    left
    change ¬ Inside L r x (blocks ha W) at he
    unfold Inside at he
    push Not at he
    rwa [first,show W 0 = x by simp [W]]
  have h₁ : out L r y W = 1 := ite_eq_left (escapes_wide ha he')
  exact le_add_left h₁.symm.le

lemma lost (ha : a+1 = (k+1)*(j+1)) (hh : 0 < h) (hl : 2*√(duration h a) < L)
    (hd : 0 ≤ D) (x y : Space) :
    hop L (duration h a) x y ≤ room ha L h (D*√(duration h a)) x y Set.univ +
      ENNReal.ofReal (Canal.rate D * crest (duration h a)) := by
  have hL : 0 < L := lt_of_le_of_lt (by positivity) hl
  have ht := duration_pos hh a
  rw [← mass ha hL hh,ENNReal.ofReal_mul (Canal.rate_pos _).le]
  refine (first_inside ha _ _ _ _ _).trans (add_le_add le_rfl ?_)
  exact (Canal.tail hL hh hd x y a).trans (mul_le_mul_right (cap hl ht (by
    change duration h a ≤ 2 * duration h a; linarith) x y) _)

end Bulk.Cabin
