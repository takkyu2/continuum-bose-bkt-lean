module

public import Bulk.ReefBranch

/-! # The exact factorial cancellation for a new starting point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}
open Surf
variable {p q : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}

lemma out_perm (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ)
    (p q : Space) (i : Fin (n+1)) (P : Vec Space (n+1)) :
    outward hv hL ht k p q i (P ∘ swap 0 i) = outward hv hL ht k p q 0 P := by
  rw [outward,outward,Cove.change,spokes_rel,Function.comp_apply,swap_apply_right]

lemma out_one (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ)
    (p q : Space) (i : Fin (n+1)) :
    (∫⁻ P, outward hv hL ht k p q i P ∂Measure.pi fun _ => box L) =
      ∫⁻ z in cell L, hop L t p z * ∫⁻ X : Vec Space n,
        spokes hv hL ht k 0 (put z X) (put q X) ∂Measure.pi fun _ => box L := by
  rw [← BoseGas2D.Gas.lintegral_comp_relabel (swap 0 i)]
  simp_rw [out_perm]
  rw [Unfold.lintegral_pi_cons _ (outward_meas _ _ _ _ _ _ _)]
  refine lintegral_congr fun z => ?_
  rw [← lintegral_const_mul' _ _ (show hop L t p z ≠ ∞ from pheat_ne_top hL ht _)]
  refine lintegral_congr fun X => ?_
  have he : Function.update (put z X) 0 q = put q X := by
    funext l; cases l using Fin.cases <;> simp
  change outward _ _ _ _ _ _ 0 (put z X) = _
  rw [outward,put_zero,he]

lemma factorial (n : ℕ) :
    (((n+1) ! :ℝ≥0∞)⁻¹) * (↑(n+1:ℕ):ℝ≥0∞) = (n ! : ℝ≥0∞)⁻¹ := by
  have h : ((n+1:ℕ):ℝ≥0∞) ≠ 0 := by simp
  rw [Nat.factorial_succ,Nat.cast_mul,ENNReal.mul_inv (Or.inl h) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_right_comm,ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _),one_mul]

lemma out_sum (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k n : ℕ) (p q : Space) :
    (((n+1) ! :ℝ≥0∞)⁻¹) * (∫⁻ P : Vec Space (n+1), ∑ i, outward hv hL ht k p q i P
      ∂Measure.pi fun _ => box L) =
      ∫⁻ z in cell L, hop L t p z * source hv hL ht n k z q := by
  rw [lintegral_finsetSum _ (fun i _ => outward_meas _ _ _ _ _ _ _)]
  simp_rw [out_one]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,factorial,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero))]
  refine lintegral_congr fun z => ?_
  rw [mul_left_comm,source]

end Bulk.Reef
