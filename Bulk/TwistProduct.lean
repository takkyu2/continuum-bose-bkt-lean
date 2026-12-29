module

public import Bulk.TwistPad
public import Bulk.LayerVariance

/-! # Multiplicative contraction across overlapping vertex sets -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal



open BoseGas2D.Gas.Phase
variable {I A D : Type} [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A] [AddCommGroup D]

theorem contracts_sum (F : I → A → D) (H : I → A → ℂ) (v : I → ℝ) (h0 : ∀ i, 0 ≤ v i)
    (hv : ∀ i, Contracts (H i) (F i) (v i)) (s : Finset I) :
    Contracts (fun f : I → A => ∏ i ∈ s, H i (f i))
      (fun f => ∑ i ∈ s, F i (f i)) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    simp only [prod_empty,sum_empty,one_mul,mul_one,sum_const,card_univ,nsmul_eq_mul,
      Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    exact mul_le_of_le_one_right (by positivity) ((Complex.re_le_norm _).trans_eq (hg _))
  | @insert i s hi ih =>
    intro g hg
    let R (f : I → A) := (∏ j ∈ insert i s, H j (f j)) * g (∑ j ∈ insert i s, F j (f j))
    have he : ∑ f : I → A, ∑ a : A, R (Function.update f i a) =
        (∑ f : I → A, R f) * (Fintype.card A:ℂ) := by
      have e := Equiv.sum_comp (Layers.exchange i) (fun p : (I → A) × A => R p.1)
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
      simp only [Layers.exchange,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at e
      rw [e,mul_comm]
    have hx := ih.product (hv i) (h0 i) g hg
    rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul] at hx
    have hu (f : I → A) (a : A) :
        R (Function.update f i a) =
          ((∏ j ∈ s, H j (f j)) * H i a) * g ((∑ j ∈ s, F j (f j)) + F i a) := by
      have h1 (j) (hj : j ∈ s) : Function.update f i a j = f j :=
        Function.update_of_ne (by rintro rfl;exact hi hj) _ _
      unfold R
      rw [prod_insert hi,sum_insert hi,Function.update_self]
      rw [prod_congr (s₁ := s) (f := fun j => H j (Function.update f i a j)) rfl
            (g := fun j => H j (f j)) (fun j hj => by rw [h1 j hj]),
          sum_congr (s₁ := s) (f := fun j => F j (Function.update f i a j)) rfl
            (g := fun j => F j (f j)) (fun j hj => by rw [h1 j hj])]
      rw [mul_comm (H i a),add_comm (F i a)]
    simp_rw [hu] at he
    rw [he,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero] at hx
    rw [prod_insert hi]
    exact le_of_mul_le_mul_right (hx.trans_eq (by ring))
      (show 0 < (Fintype.card A:ℝ) by exact_mod_cast Fintype.card_pos)

end Bulk.Vector
