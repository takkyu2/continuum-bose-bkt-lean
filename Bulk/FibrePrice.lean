module

public import Bulk.FibreDiagonal

/-! # The trace of the accelerated kernel in terms of the smaller zero-winding trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux LoopBounds
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


lemma sym_comp (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (w : Wind)
    {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Fin n → Space} (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun a => sym v L t w (X a) (Y a)) :=
  by
    simp only [← eq_sym hv hL ht]
    exact Finset.measurable_fun_sum _ fun π _ =>
      (slice L (exactHeat hv hL ht n) w).measurable_comp hx (measurable_relabel π hy)

lemma diagonal_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ)
    (p : Fin (n+1)) : Measurable (diagonal v L t r p) :=
  ((measurable_pheat _ _).comp ((measurable_pi_apply p).sub (measurable_pi_apply 0))).mul
    (sym_comp (n:=n) hv hL ht 0 measurable_drop measurable_drop)

lemma int_diag_zero (hL : 0 < L) (hv : IsRepulsive v) (ht : 0 < t) (r : ℝ) (n : ℕ) :
    (∫⁻ X, diagonal v L t r 0 X ∂confM (box L) (n+1)) =
      (ENNReal.ofReal (L^3) * pheat L (r*t) 0) *
       ∫⁻ Y, sym v L t 0 Y Y ∂confM (box L) n := by
  have h := int_split (n:=n) (box L) (f:=fun _ => pheat L (r*t) 0)
    (g:=fun Y => sym v L t 0 Y Y) measurable_const
    (sym_comp (n:=n) hv hL ht 0 measurable_id measurable_id)
  rw [lintegral_const,box,Measure.restrict_apply_univ,Unfold.volume_cell hL,mul_comm (pheat _ _ _)] at h
  simpa only [diagonal,sub_self] using h

lemma int_diag_succ (hL : 0 < L) (hv : IsRepulsive v) (ht : 0 < t) (hr : 0 < r)
    (i : Fin n) :
    (∫⁻ X, diagonal v L t r i.succ X ∂confM (box L) (n+1)) =
       ∫⁻ Y, sym v L t 0 Y Y ∂confM (box L) n := by
  have hm := diagonal_meas hv hL ht r i.succ
  unfold confM
  rw [Unfold.lintegral_pi_cons _ hm]
  simp only [diagonal,drop,Function.comp_def,Fin.cons_zero,Fin.cons_succ]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun Y => ?_
    simp_rw [pheat_sub_comm L (r*t) (Y i)]
    rw [lintegral_mul_const _ (by fun_prop),box,lintegral_cell_pheat hL (by positivity),one_mul]
  exact ((show Measurable fun p : Space × (Fin n → Space) => pheat L (r*t) (p.2 i - p.1)
    by fun_prop).mul (sym_comp (n:=n) hv hL ht 0 measurable_snd measurable_snd)).aemeasurable


lemma loose_unnorm (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hr : 0 < r) (n : ℕ)
    (w : Wind) :
    (∫⁻ X, plain (slice L (loose hv hL ht r n) w) X ∂confM (box L) (n+1)) ≤
      (n + ENNReal.ofReal (L^3) * pheat L (r*t) 0) *
      ∫⁻ Y, plain (slice L (exactHeat hv hL ht n) 0) Y ∂confM (box L) n := by
  have hm := diagonal_meas hv hL ht r (n:=n)
  have he (Y : Fin n → Space) : plain (slice L (exactHeat hv hL ht n) 0) Y =
      sym v L t 0 Y Y := eq_sym hv hL ht 0 Y Y
  have ha (p : Fin (n+1)) : Measurable fun X => diagonal v L t r p X +
      diagonal v L t r p (X ∘ swap 0 p) :=
    (hm p).add ((hm p).comp (measurable_relabel _ measurable_id))
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine (lintegral_mono (diag_bound hv hL ht r w)).trans_eq ?_
  rw [lintegral_finsetSum _ fun p _ => ha p]
  simp_rw [lintegral_add_left (hm _),lintegral_relabel,he]
  rw [sum_add_distrib,← two_mul]
  congr 1
  rw [Fin.sum_univ_succ,int_diag_zero hL hv ht]
  simp_rw [int_diag_succ hL hv ht hr]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_mul,add_comm]

lemma loose_tr (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hr : 0 < r) (n : ℕ) (w : Wind) :
    ((n+1:ℕ):ℝ≥0∞) * mass L w (loose hv hL ht r n) ≤
      (n + ENNReal.ofReal (L^3) * pheat L (r*t) 0) * mass L 0 (exactHeat hv hL ht n) := by
  have hc : ((n+1:ℕ):ℝ≥0∞) ≠ 0 := by simp
  unfold mass
  rw [← plain_tr,← plain_tr,← mul_assoc,Nat.factorial_succ,Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hc) (Or.inl (ENNReal.natCast_ne_top _)),← mul_assoc,
    ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _),one_mul,mul_left_comm _ ((n ! : ℝ≥0∞)⁻¹)]
  exact mul_le_mul_right (loose_unnorm hv hL ht hr n w) _

end Bulk.Half.Fibre
