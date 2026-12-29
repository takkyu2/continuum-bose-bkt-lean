module

public import Bulk.FibreBase

/-! # The pointwise bosonic Gram kernel at fixed winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


open Cut

def net (g : Move n) : Wind := ∑ i, g.shift i

def sym (v : Space → ℝ≥0∞) (L t : ℝ) (w : Wind) (X Y : Fin n → Space) :=
  ∑' g : Move n, lifted v L t X (Cut.move L g Y) * pick w (net g)

lemma eq_sym (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (w : Wind) (X Y : Fin n → Space) :
    ∑ π : Perm (Fin n), (slice L (exactHeat hv hL ht n) w).1 X (Y ∘ π) = sym v L t w X Y := by
  rw [sym,tsum_move]
  rfl

lemma sym_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (w : Wind) :
    Measurable (Function.uncurry (sym v L t w (n:=n))) := by
  change Measurable fun p : (Fin n → Space) × (Fin n → Space) => sym v L t w p.1 p.2
  simp only [← eq_sym hv hL ht]
  exact Finset.measurable_fun_sum _ fun π _ =>
    (slice L (exactHeat hv hL ht n) w).measurable_comp measurable_fst (measurable_relabel π measurable_snd)

lemma net_merge (g k : Move n) : net (g*k⁻¹) = net g - net k := by
  simp only [net,mul_shift,Finset.sum_add_distrib]
  rw [Equiv.sum_comp g.perm (k⁻¹).shift]
  simp only [inv_shift,Finset.sum_neg_distrib]
  rw [Equiv.sum_comp k.perm⁻¹ k.shift,sub_eq_add_neg,add_comm]

lemma reflected (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (Y Z : Fin n → Space) (k : Move n) :
    lifted v L t Z (Cut.move L k⁻¹ Y) = lifted v L t Y (Cut.move L k Z) := by
  have h := (lifted_invariant hv hL ht).inv k Z (Cut.move L k⁻¹ Y)
  rw [← move_mul,mul_inv_cancel,move_one] at h
  rw [← h,lifted,plane_symm hv hL ht]
  rfl

lemma bundle {I : Type} (f : I → ℝ≥0∞) (g : I → Wind) (a : Wind → ℝ≥0∞) :
    (∑' i, f i * a (g i)) = ∑' x, (∑' i, f i * pick x (g i)) * a x := by
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun i => ?_
  simp_rw [mul_right_comm (f i) (pick _ _)]
  exact (select (g i) (fun x => f i * a x)).symm

lemma gram_sym (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (w : Wind) (X Y : Fin n → Space) :
    (n ! : ℝ≥0∞) * sym v L (2*t) w X Y =
    ∫⁻ Z, ∑' x, sym v L t x Y Z * sym v L t (w+x) X Z ∂Limit.cellVol L n := by
  have hk := lifted_invariant (n:=n) hv hL ht
  refine (fold_chain (isFold_move hL n) hk hk (lifted_join hv hL ht) X Y (fun g => pick w (net g))).trans ?_
  refine lintegral_congr fun Z => ?_
  rw [← (Equiv.inv (Move n)).tsum_eq]
  have he (g k : Move n) : pick w (net (g*k⁻¹)) = pick (w+net k) (net g) := by
    simp only [pick,net_merge,eq_sub_iff_add_eq]
  simp only [Equiv.inv_apply,reflected hv hL ht,he]
  exact bundle (fun k => lifted v L t Y (Cut.move L k Z)) net (fun x => sym v L t (w+x) X Z)

end Bulk.Half.Fibre
