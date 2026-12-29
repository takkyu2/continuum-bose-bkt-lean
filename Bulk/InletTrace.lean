module

public import Bulk.InletWiden

/-! # Finite-volume traces for kernels and their marked variants -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

def trace (L : ℝ) (n : ℕ) (D : Vec Space n → ℝ≥0∞) (A : Map n) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), Pairs L π (tag D (wrap L A))

lemma trace_eq (L : ℝ) {D : Vec Space n → ℝ≥0∞} (hd : Measurable D)
    {A : Map n} (ha : Measurable (Function.uncurry A)) :
    trace L n D A = mean L (fun P => D P * ∑ π : Perm (Fin n), wrap L A P (P ∘ π)) := by
  unfold trace mean Pairs tag
  congr 1
  symm
  simp_rw [mul_sum]
  refine lintegral_finsetSum _ fun π _ => ?_
  exact hd.mul ((wrap_meas ha L).comp
    (show Measurable fun P : Vec Space n => (P,P ∘ π) by unfold Function.comp;fun_prop))

lemma trace_lim (hL : 0 < L) {D : Vec Space n → ℝ≥0∞} (hd : Measurable D)
    (hu : ∀ P, D P ≤ U) (hf : U ≠ ∞) {A : ℕ → Map n} {B : Map n}
    (ha : ∀ j, Measurable (Function.uncurry (A j)))
    (hb : ∀ j P Q, wrap L (A j) P Q ≤ K) (hk : K ≠ ∞)
    (hc : ∀ P Q, Tendsto (fun j => wrap L (A j) P Q) atTop (𝓝 (wrap L B P Q))) :
    Tendsto (fun j => trace L n D (A j)) atTop (𝓝 (trace L n D B)) := by
  refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun π _ =>
    pairs_lim hL π (fun j => tag_meas hd (wrap_meas (ha j) L))
      (fun j P Q => mul_le_mul' (hu P) (hb j P Q)) (ENNReal.mul_ne_top hf hk)
      fun P Q => ENNReal.Tendsto.const_mul (hc P Q) (Or.inr ((hu P).trans_lt hf.lt_top).ne))
    (Or.inr (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero)))

def meshMap (hv : IsRepulsive v) (hL : 0 < L) (t : ℝ) (n j : ℕ) : Map n :=
  steps v L (t/(j+1)) (cutoff hv hL) j

lemma mesh_meas (hv : IsRepulsive v) (hL : 0 < L) (t : ℝ) (n j : ℕ) :
    Measurable (Function.uncurry (meshMap hv hL t n j)) :=
  step_meas hv.measurable _ _ _ _

lemma mesh_bound (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n j : ℕ) (P Q : Vec Space n) :
    meshMap hv hL t n j P Q ≤ free t P Q :=
  ENNReal.ofReal_le_ofReal ((isDominated_gridKernel hv.measurable L ht (cutoff hv hL) j).le P Q)

end Bulk.Inlet
