module

public import Bulk.InletMark

/-! # The permutation split for an observed leg with doubled diffusion time -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rivulet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

def stream (v : Space → ℝ≥0∞) (L t : ℝ) (p q : Space) (i : Fin n) (P : Vec Space n) :=
  hop L (2*t) p (P i) * symHeat v L t P (Function.update P i q)

def blade (v : Space → ℝ≥0∞) (L t : ℝ) (P Q : Vec Space (n+1)) :=
  ∑ π : Perm (Fin (n+1)), wrap L (widen t (lifted v L t)) P (Q ∘ π)

lemma split (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (p q : Space) (P : Vec Space n) :
    blade v L t (put p P) (put q P) =
      hop L (2*t) p q * symHeat v L t P P + ∑ i, stream v L t p q i P := by
  rw [blade,← Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type,
    Fin.sum_univ_succ,← heat_bose hv hL ht,mul_sum]
  congr 1
  · refine sum_congr rfl fun τ _ => ?_
    change wrap L (widen t (lifted v L t)) (put p P) (put q P ∘ Cove.extend τ) = _
    rw [wrap_widen,wideBox,extend_put,put_zero,put_zero,drop_put,drop_put]
    rfl
  refine sum_congr rfl fun i _ => ?_
  rw [stream,← heat_bose hv hL ht,mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  change wrap L (widen t (lifted v L t)) (put p P) (put q P ∘ Reef.front i τ) = _
  have he : drop (put q P ∘ Reef.front i τ) = Function.update P i q ∘ τ := by
    rw [← jump]
    funext l
    simp [Reef.front,drop]
  rw [wrap_widen,wideBox,he,drop_put,put_zero,Function.comp_apply,Reef.front_zero,put_succ]
  rfl

lemma stream_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (p q : Space) (i : Fin n) : Measurable (stream v L t p q i) := by
  unfold stream
  refine Measurable.mul (by fun_prop) (phys_meas hv hL ht measurable_id ?_)
  apply measurable_pi_lambda
  intro l
  by_cases he : l = i
  · subst l; simp
  simp only [Function.update_of_ne he]
  fun_prop

end Bulk.Rivulet
