module

public import Bulk.RivuletSplit

/-! # Integrating the outgoing term in the longer first step -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rivulet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

def flow (v : Space → ℝ≥0∞) (L t : ℝ) (W : Space → ℝ≥0∞) (p q : Space)
    (i : Fin n) (P : Vec Space n) := factors W P * stream v L t p q i P

lemma flow_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (p q : Space) (i : Fin n) : Measurable (flow v L t W p q i) :=
  (factors_meas hW).mul (stream_meas hv hL ht p q i)

lemma flow_rel (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (W : Space → ℝ≥0∞)
    (p q : Space) (i : Fin (n+1)) (P : Vec Space (n+1)) :
    flow v L t W p q i (P ∘ swap 0 i) = flow v L t W p q 0 P := by
  have he := wheel_rel hv hL ht 0 (fun _ => 1) 0 i P (Function.update P 0 q) (swap 0 i)
  simp only [wheel_zero,one_mul] at he
  rw [flow,flow,factors_perm,stream,stream,Cove.change,he,Function.comp_apply,swap_apply_right]

lemma flow_label (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (p q : Space) (i : Fin (n+1)) :
    (∫⁻ P, flow v L t W p q i P ∂Measure.pi fun _ => box L) =
      ∫⁻ z in cell L, W z * hop L (2*t) p z * ∫⁻ X : Vec Space n,
        factors W X * symHeat v L t (put z X) (put q X) ∂Measure.pi fun _ => box L := by
  rw [← BoseGas2D.Gas.lintegral_comp_relabel (swap 0 i)]
  simp_rw [flow_rel hv hL ht]
  rw [Unfold.lintegral_pi_cons _ (flow_meas hv hL ht hW _ _ _)]
  refine lintegral_congr fun z => ?_
  have hm : Measurable fun X : Vec Space n =>
      factors W X * symHeat v L t (put z X) (put q X) :=
    (factors_meas hW).mul (phys_meas hv hL ht
      (show Measurable (fun X : Vec Space n => put z X) by fun_prop)
      (show Measurable (fun X : Vec Space n => put q X) by fun_prop))
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun X => ?_
  have he : Function.update (put z X) 0 q = put q X := by
    funext l; cases l using Fin.cases <;> simp
  change flow _ _ _ _ _ _ 0 (put z X) = _
  rw [flow,stream,factors_put,put_zero,he,mul_mul_mul_comm]

lemma flow_all (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (n : ℕ) (p q : Space) :
    mean L (fun P : Vec Space (n+1) => ∑ i, flow v L t W p q i P) =
      ∫⁻ z in cell L, W z * hop L (2*t) p z * den v L t W n z q := by
  rw [mean,lintegral_finsetSum _ (fun i _ => flow_meas hv hL ht hW p q i)]
  simp_rw [flow_label hv hL ht hW]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,Reef.factorial,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero))]
  refine lintegral_congr fun z => ?_
  rw [mul_left_comm,den]

end Bulk.Rivulet
