module

public import Bulk.InletTrace

/-! # Mesh limits for the original gas and the single released row -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

lemma mesh_limit (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    {D : Vec Space n → ℝ≥0∞} (hd : Measurable D) (hu : ∀ P, D P ≤ U) (hf : U ≠ ∞) :
    Tendsto (fun j => trace L n D (meshMap hv hL t n j)) atTop
      (𝓝 (trace L n D (lifted v L t))) := by
  refine trace_lim hL hd hu hf (mesh_meas hv hL t n) ?_
    (ENNReal.pow_ne_top (n:=n) (pheat_ne_top hL ht 0))
    (wrap_lim hL ht (mesh_bound hv hL ht n) (limit_steps hv hL ht))
  intro j P Q
  refine le_trans ?_ (wrap_free hL ht P Q)
  exact ENNReal.tsum_le_tsum fun _ => mesh_bound hv hL ht n j _ _

lemma wide_limit (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    {D : Vec Space (n+1) → ℝ≥0∞} (hd : Measurable D) (hu : ∀ P, D P ≤ U) (hf : U ≠ ∞) :
    Tendsto (fun j => trace L (n+1) D (widen t (meshMap hv hL t n j))) atTop
      (𝓝 (trace L (n+1) D (widen t (lifted v L t)))) :=
  trace_lim hL hd hu hf (fun j => widen_meas (mesh_meas hv hL t n j) _)
    (fun j => widen_bound hL ht (mesh_bound hv hL ht n j))
    (ENNReal.mul_ne_top (pheat_ne_top hL (by positivity) _) (ENNReal.pow_ne_top (pheat_ne_top hL ht _)))
    (widen_lim hL ht (mesh_bound hv hL ht n) (limit_steps hv hL ht))

lemma lifted_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    Measurable (Function.uncurry (lifted (n:=n) v L t)) :=
  (lifted_invariant hv hL ht).measurable

end Bulk.Inlet
