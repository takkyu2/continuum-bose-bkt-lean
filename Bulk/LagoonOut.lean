module

public import Bulk.LagoonBranch
public import Bulk.LagoonWeight

/-! # Cancelling the number of possible next labels against the factorial -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lagoon
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}

def out (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (W : Space → ℝ≥0∞) (B : ℝ≥0∞)
    (F : Space → ℝ≥0∞) (k : ℕ) (p q : Space) (i : Fin n) (P : Vec Space n) :=
  factors W P * outward hv hL ht B F k p q i P

lemma out_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (B : ℝ≥0∞) (hF : Measurable F) (k : ℕ) (p q : Space) (i : Fin n) :
    Measurable (out hv hL ht W B F k p q i) :=
  (factors_meas hW).mul (outward_meas hv hL ht B hF k p q i)

lemma out_rel (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (W : Space → ℝ≥0∞)
    (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (k : ℕ) (p q : Space) (i : Fin (n+1)) (P : Vec Space (n+1)) :
    out hv hL ht W B F k p q i (P ∘ swap 0 i) = out hv hL ht W B F k p q 0 P := by
  rw [out,out,factors_perm,outward,outward,Cove.change,wheel_rel,Function.comp_apply,swap_apply_right]

lemma out_label (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (B : ℝ≥0∞) (hF : Measurable F) (k : ℕ) (p q : Space) (i : Fin (n+1)) :
    (∫⁻ P, out hv hL ht W B F k p q i P ∂Measure.pi fun _ => box L) =
      ∫⁻ z in cell L, W z * hop L t p z * ∫⁻ X : Vec Space n,
        factors W X * wheel hv hL ht B F k 0 (put z X) (put q X) ∂Measure.pi fun _ => box L := by
  rw [← BoseGas2D.Gas.lintegral_comp_relabel (swap 0 i)]
  simp_rw [out_rel]
  rw [Unfold.lintegral_pi_cons _ (out_meas hv hL ht hW B hF _ _ _ _)]
  refine lintegral_congr fun z => ?_
  have hm : Measurable fun X : Vec Space n =>
      factors W X * wheel hv hL ht B F k 0 (put z X) (put q X) :=
    by
      refine Measurable.mul (factors_meas hW) ?_
      exact wheel_meas hv hL ht B hF k 0 (show Measurable (fun X : Vec Space n => put z X) by fun_prop)
        (show Measurable (fun X : Vec Space n => put q X) by fun_prop)
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun X => ?_
  have he : Function.update (put z X) 0 q = put q X := by
    funext l; cases l using Fin.cases <;> simp
  change out _ _ _ _ _ _ _ _ _ 0 (put z X) = _
  rw [out,outward,factors_put,put_zero,he,mul_mul_mul_comm]

lemma out_all (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (B : ℝ≥0∞) (hF : Measurable F) (k n : ℕ) (p q : Space) :
    (((n+1) ! :ℝ≥0∞)⁻¹) * (∫⁻ P : Vec Space (n+1), ∑ i, out hv hL ht W B F k p q i P
      ∂Measure.pi fun _ => box L) =
      ∫⁻ z in cell L, W z * hop L t p z * chain hv hL ht W B F n k z q := by
  rw [lintegral_finsetSum _ (fun i _ => out_meas hv hL ht hW B hF k p q i)]
  simp_rw [out_label hv hL ht hW B hF]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,Reef.factorial,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero))]
  refine lintegral_congr fun z => ?_
  rw [mul_left_comm,chain]

end Bulk.Lagoon
