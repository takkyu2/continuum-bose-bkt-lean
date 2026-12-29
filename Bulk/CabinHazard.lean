module

public import Bulk.CabinField

/-! # The exterior observable is a sum of one-point costs -/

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


def visit (L h r : ℝ) (x : Space) (i : Fin n) (Q : Leg j) :=
  ∑ u, focus L r (age (duration h j) (phase h u) i) x (Q u)

def hazard (L h r : ℝ) (n : ℕ) (x : Space) (E : Paths m j) :=
  ∑ i : Fin n, ∑ w, h * visit L h r x i (E w)

lemma visit_nn (L h r : ℝ) (x : Space) (i : Fin n) (Q : Leg j) : 0 ≤ visit L h r x i Q :=
  sum_nonneg fun _ _ => focus_nn _ _ _ _ _

lemma hazard_nn (hh : 0 < h) (L r : ℝ) (n : ℕ) (x : Space) (E : Paths m j) :
    0 ≤ hazard L h r n x E :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg hh.le (visit_nn _ _ _ _ _ _)

lemma hazard_meas {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Space} {e : Ω → Paths m j}
    (hf : Measurable f) (he : Measurable e) (L h r : ℝ) (n : ℕ) :
    Measurable fun z => hazard L h r n (f z) (e z) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun w _ =>
    measurable_const.mul (Finset.measurable_sum _ fun u _ =>
      measure_focus hf (show Measurable (fun z => e z w u) by fun_prop) _ _ _)

end Bulk.Cabin
