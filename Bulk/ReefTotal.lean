module

public import Bulk.ReefTrace

/-! # The trace of the weighted sum is the diagonal integral of the released path -/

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

lemma spokes_int (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ)
    (i : Fin (n+1)) :
    (∫⁻ P : Vec Space (n+1), spokes hv hL ht k i P P ∂Measure.pi fun _ => box L) =
      ∫⁻ p in cell L, ∫⁻ X : Vec Space n, spokes hv hL ht k 0 (put p X) (put p X)
        ∂Measure.pi fun _ => box L := by
  rw [← BoseGas2D.Gas.lintegral_comp_relabel (swap 0 i)]
  simp_rw [spokes_rel,swap_apply_right]
  exact Unfold.lintegral_pi_cons _ (spokes_meas hv hL ht k 0 measurable_id measurable_id)

theorem spokes_sum (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k n : ℕ) :
    (((n+1) ! : ℝ≥0∞)⁻¹) * (∫⁻ P : Vec Space (n+1), ∑ i, spokes hv hL ht k i P P
      ∂Measure.pi fun _ => box L) = ∫⁻ p in cell L, source hv hL ht n k p p := by
  have hm (i : Fin (n+1)) : Measurable fun X => spokes hv hL ht k i X X :=
    spokes_meas hv hL ht k i measurable_id measurable_id
  rw [lintegral_finsetSum _ (fun i _ => hm i)]
  simp_rw [spokes_int]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,factorial,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero))]
  rfl

lemma trace_gain (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n k : ℕ) (b : ℝ)
    (hg : ∀ (π : Perm (Fin (n+1))) (P Q : Vec Space (n+1)),
      ENNReal.ofReal (1+b) * (((n+1:ℕ):ℝ≥0∞) * (Half.heat hv hL (one_div_pos.mpr hT) (n+1)).1 P Q) ≤
        ∑ i, marked hv hL (one_div_pos.mpr hT) k π i P Q) :
    ENNReal.ofReal (1+b) * (((n+1:ℕ):ℝ≥0∞) * Z v L T (n+1)) ≤
      ∫⁻ p in cell L, source hv hL (one_div_pos.mpr hT) n k p p := by
  let ht := one_div_pos.mpr hT
  rw [← mul_assoc,← stop_branch hv hL hT,← spokes_sum]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  rw [← heat_bose hv hL ht,mul_sum]
  simp only [spokes]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun π _ => by rw [mul_assoc]; exact hg π P _

end Bulk.Reef
