module

public import Bulk.ReefTrace

/-! # Iterating through a prescribed number of successors -/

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

lemma strip_add_one (v : Space → ℝ≥0∞) (hL : 0 < L) (hT : 0 < T)
    (n k : ℕ) (p q : Space) :
    strip v L T n (k+1) p q =
      hop L (1/T) p q * Z v L T (n+k+1) +
      ∫⁻ z in cell L, hop L (1/T) p z * strip v L T n k z q := by
  rw [strip,sum_range_succ',add_comm]
  simp only [Nat.zero_add,Nat.cast_one,one_mul,← Nat.add_assoc,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  congr 1
  simp only [strip,Finset.mul_sum]
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [← mul_assoc]
  rw [lintegral_mul_const _ (by fun_prop),lintegral_hop_mul_hop hL (one_div_pos.mpr hT)
    (by positivity)]
  congr 3;push_cast;ring

theorem peel_one (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n k : ℕ) (p q : Space) :
    source hv hL (one_div_pos.mpr hT) (n+k) k p q ≤
      2 * strip v L T n k p q + Z v L T (n+1) * ENNReal.ofReal ((n+1:ℝ)/L^3) := by
  induction k generalizing p with
  | zero =>
    simp only [Nat.add_zero,source_zero hv hL hT,strip,range_zero,sum_empty,mul_zero,zero_add,Dens]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (density_bounds hv hL hT n p q).2.2) _
  | succ k ih =>
    let B := Z v L T (n+1) * ENNReal.ofReal ((n+1:ℝ)/L^3)
    have he : (∫⁻ z in cell L, hop L (1/T) p z * (2 * strip v L T n k z q + B)) =
        2 * (∫⁻ z in cell L, hop L (1/T) p z * strip v L T n k z q) + B := by
      have hm : Measurable fun z => hop L (1/T) p z * strip v L T n k z q := by unfold strip;fun_prop
      simp_rw [mul_add,mul_left_comm (hop _ _ _ _) (2:ℝ≥0∞)]
      rw [lintegral_add_left (hm.const_mul 2),lintegral_const_mul _ hm,
        lintegral_mul_const _ (by fun_prop),lintegral_hop hL (one_div_pos.mpr hT),one_mul]
    rw [← Nat.add_assoc,strip_add_one v hL hT,mul_add,← mul_assoc,add_assoc (2 * hop _ _ _ _ * _),← he]
    exact (source_step hv hL hT _ _ _ _).trans
      (add_le_add le_rfl (lintegral_mono fun z => mul_le_mul_right (ih z) _))

end Bulk.Reef
