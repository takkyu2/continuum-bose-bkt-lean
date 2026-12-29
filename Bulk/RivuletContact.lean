module

public import Bulk.RivuletFlow
public import Bulk.InletTime

/-! # Expression of the time-smearing error by two diagonal densities -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rivulet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

def contact (v : Space → ℝ≥0∞) (L t : ℝ) (W : Space → ℝ≥0∞) (n : ℕ) (p : Space) :=
  mean L fun P : Vec Space n => factors W P * blade v L t (put p P) (put p P)

lemma contact_eq (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (n : ℕ) (p : Space) :
    contact v L t W (n+1) p = pheat L (2*t) 0 * total v L t W (n+1) +
      ∫⁻ z in cell L, W z * hop L (2*t) p z * den v L t W n z p := by
  let c := pheat L (2*t) 0
  have hm : Measurable fun P : Vec Space (n+1) => factors W P * symHeat v L t P P := by
    refine Measurable.mul (factors_meas hW) ?_
    exact phys_meas hv hL ht (n:=n+1) measurable_id measurable_id
  change _ = c * total _ _ _ _ _ + _
  rw [contact,← flow_all hv hL ht hW,mean,mean,Lagoon.total,mul_left_comm c,
    ← mul_add,← lintegral_const_mul c hm,← lintegral_add_left (hm.const_mul c)]
  refine congrArg _ (lintegral_congr fun P => ?_)
  rw [split hv hL ht,hop_self,mul_add,mul_sum,mul_left_comm (factors _ _) (pheat _ _ _)]
  rfl

lemma diagonal_meas {A : Inlet.Map n} (ha : Measurable (Function.uncurry A)) (L : ℝ) :
    Measurable (fun P : Vec Space n =>
      ∑ π : Perm (Fin n), wrap L A P (P ∘ π)) := by
  refine Finset.measurable_sum _ fun π _ => ?_
  have hp : Measurable (fun P : Vec Space n => (P,P ∘ π)) := by unfold Function.comp;fun_prop
  exact (wrap_meas ha L).comp hp

lemma blade_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    Measurable fun P : Vec Space (n+1) => blade v L t P P :=
  diagonal_meas (widen_meas (lifted_meas hv hL ht n) t) L

lemma extra_eq (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (R : ℝ) (o : Space) (n : ℕ) :
    extra L t R W o n (lifted v L t) =
      ∫⁻ p in cell L, mix L R o p * (W p * contact v L t W n p) := by
  have hm := special_meas hW (mix_meas L R o) n
  have hk := widen_meas (lifted_meas hv hL ht n) t
  rw [extra,trace_eq L hm hk,mean,← mul_assoc,mul_comm (↑(n+1:ℕ) : ℝ≥0∞),Reef.factorial]
  change _ * (∫⁻ P : Vec Space (n+1), special W (mix L R o) P * blade v L t P P ∂Measure.pi fun _ => box L) = _
  have hg : Measurable fun P : Vec Space (n+1) =>
      special W (mix L R o) P * blade v L t P P := hm.mul (blade_meas hv hL ht n)
  rw [Unfold.lintegral_pi_cons _ hg,← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero))]
  refine lintegral_congr fun p => ?_
  have hf : Measurable fun P : Vec Space n => factors W P * blade v L t (put p P) (put p P) :=
    (factors_meas hW).mul ((blade_meas hv hL ht n).comp (put_meas measurable_const measurable_id))
  rw [contact,mean,mul_left_comm (W p),mul_left_comm (mix _ _ _ p),
    ← mul_assoc (mix _ _ _ p),← lintegral_const_mul _ hf]
  refine congrArg _ (lintegral_congr fun P => ?_)
  change special W (mix L R o) (put p P) * blade v L t (put p P) (put p P) = _
  rw [special,put_zero,factors_put];ring

end Bulk.Rivulet
