module

public import Bulk.CovePull
public import Bulk.CoveTorus

/-! # A two-step comparison with the actual interacting return -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open Half Surf

def couple (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (x z u : Space) :=
  (Half.heat hv hL ht 2).1 (duo x z) (duo z u)

@[fun_prop] lemma couple_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    {Ω : Type} [MeasurableSpace Ω] {f g h : Ω → Space}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun w => couple hv hL ht (f w) (g w) (h w) :=
  (Half.heat hv hL ht 2).measurable_comp (by unfold duo; fun_prop) (by unfold duo; fun_prop)

lemma shut_one (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Space) :
    shut (Half.box L) (first hv hL (one_div_pos.mpr hT) n x) y ≤
      hop L (1/T) x y * Z v L T n := by
  refine shut_le hv hL hT y fun X Y => ?_
  exact heat_drop hv hL (one_div_pos.mpr hT) (put x X) (put y Y)

lemma shut_two (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x z y : Space) :
    shut (Half.box L) (advance (first hv hL (one_div_pos.mpr hT) (n+1) x) z) y ≤
      hop L (1/T) x z * hop L (1/T) z y * Z v L T n := by
  have ht := one_div_pos.mpr hT
  refine shut_le hv hL hT y fun X Y => ?_
  rw [mul_assoc]
  exact (heat_drop hv hL ht (put x (put z X)) (put z (put y Y))).trans
    (mul_le_mul_right (heat_drop hv hL ht (put z X) (put y Y)) _)

lemma pass_two (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x z u y : Space) :
    total (Half.box L) (advance (advance
      (first hv hL (one_div_pos.mpr hT) (n+2) x) z) u) y ≤
      couple hv hL (one_div_pos.mpr hT) x z u * Dens v L T n u y := by
  rw [← first_val hv hL hT]
  exact total_le (fun X a Y => torus_pair hv hL (one_div_pos.mpr hT) x z z u
    (put u X) (put a Y)) (first_nice hv hL _ _ _) _

end Bulk.Cove
