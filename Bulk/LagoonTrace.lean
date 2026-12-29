module

public import Bulk.LagoonSample
public import Bulk.LagoonBase

/-! # Reduction of the diagonal sum to the inspected integral -/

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

def mean (L : ℝ) {n : ℕ} (G : Vec Space n → ℝ≥0∞) :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ P, G P ∂Measure.pi fun _ => box L

lemma inspected_eq (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (s : ℝ) (o : Space) (B : ℝ≥0∞) (hF : Measurable F) (n k : ℕ) :
    mean L (sample (n:=n+1) hv hL ht W s o B F k) = inspected hv hL ht W s o B F n k := by
  unfold mean sample
  rw [lintegral_finsetSum _ (fun i _ => tag_meas hv hL ht hW s o B hF k i)]
  simp_rw [tag_each hv hL ht hW s o B hF]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,Reef.factorial,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero))]
  refine lintegral_congr fun p => ?_
  have hm : Measurable fun X : Vec Space n =>
      factors W X * wheel hv hL ht B F k 0 (put p X) (put p X) := by
    refine Measurable.mul (factors_meas hW) ?_
    exact wheel_meas hv hL ht B hF k 0 (show Measurable (fun X : Vec Space n => put p X) by fun_prop)
      (show Measurable (fun X : Vec Space n => put p X) by fun_prop)
  rw [chain,mul_left_comm (W p),mul_left_comm (disk _ _ _ p),← mul_assoc (disk _ _ _ p),
    ← lintegral_const_mul _ hm]
  refine congrArg _ (lintegral_congr fun X => ?_)
  rw [oneTag,put_zero,factors_put];ring

lemma inspected_zero (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (s : ℝ) (o : Space) (n : ℕ) :
    inspected hv hL ht W s o 0 (fun _ => 1) n 0 =
      (∫⁻ p in cell L, disk L s o p * (W p * den v L t W n p p)) := by
  unfold inspected
  simp only [chain_nil hv hL ht hW,one_mul]

end Bulk.Lagoon
