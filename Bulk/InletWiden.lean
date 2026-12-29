module

public import Bulk.InletPairs

/-! # Changing the diffusion time in the first row of a periodic kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

def widen (t : ℝ) (A : Map n) (P Q : Vec Space (n+1)) :=
  walk (2*t) (P 0) (Q 0) * A (drop P) (drop Q)

def wideBox (L t : ℝ) (A : Map n) (P Q : Vec Space (n+1)) :=
  hop L (2*t) (P 0) (Q 0) * A (drop P) (drop Q)

lemma widen_meas {A : Map n} (ha : Measurable (Function.uncurry A)) (t : ℝ) :
    Measurable (Function.uncurry (widen t A)) := by
  unfold Function.uncurry widen
  refine Measurable.mul (by fun_prop) (ha.comp (show Measurable fun w :
    Vec Space (n+1) × Vec Space (n+1) => (drop w.1,drop w.2) by unfold drop;fun_prop))

lemma wrap_widen (L t : ℝ) (A : Map n) :
    wrap L (widen t A) = wideBox L t (wrap L A) := by
  funext P Q
  rw [wrap,wideBox,hop,pheat,← (Fin.consEquiv fun _ => Fin 3 → ℤ).tsum_eq,tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  rw [wrap,← ENNReal.tsum_mul_left]
  refine tsum_congr fun Z => ?_
  simp only [widen,walk,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,drop,
    Function.comp_def,add_sub_right_comm]

lemma widen_bound (hL : 0 < L) (ht : 0 < t) {A : Map n}
    (hb : ∀ P Q, A P Q ≤ free t P Q) (P Q : Vec Space (n+1)) :
    wrap L (widen t A) P Q ≤ pheat L (2*t) 0 * pheat L t 0 ^ n := by
  rw [wrap_widen,wideBox]
  refine mul_le_mul' (hop_le hL (by positivity) _ _) (le_trans ?_ (wrap_free hL ht (drop P) (drop Q)))
  exact ENNReal.tsum_le_tsum fun _ => hb _ _

lemma widen_lim (hL : 0 < L) (ht : 0 < t) {A : ℕ → Map n} {B : Map n}
    (hb : ∀ j P Q, A j P Q ≤ free t P Q)
    (hc : ∀ P Q, Tendsto (fun j => A j P Q) atTop (𝓝 (B P Q))) (P Q : Vec Space (n+1)) :
    Tendsto (fun j => wrap L (widen t (A j)) P Q) atTop (𝓝 (wrap L (widen t B) P Q)) := by
  simp_rw [wrap_widen,wideBox]
  exact ENNReal.Tendsto.const_mul (wrap_lim hL ht hb hc _ _)
    (Or.inr (pheat_ne_top hL (by positivity) _))

end Bulk.Inlet
