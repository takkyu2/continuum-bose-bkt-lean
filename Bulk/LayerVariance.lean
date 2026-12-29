module

public import Bulk.Layers

/-! # Addition of conditional variances across parallel layers -/

@[expose] public section
noncomputable section
open MeasureTheory Finset BoseGas2D
namespace Bulk.Layers
open Bulk.Cubic

section Product

variable {I A D : Type*} [DecidableEq I]

def exchange (i : I) : (I → A) × A ≃ (I → A) × A :=
  let f := fun p : (I → A) × A => (Function.update p.1 i p.2,p.1 i)
  { toFun := f
    invFun := f
    left_inv := by rintro ⟨a,b⟩; simp [f]
    right_inv := by rintro ⟨a,b⟩; simp [f] }

variable [Fintype I] [Fintype A] [Nonempty A] [AddCommGroup D]

theorem risk_sum (F : I → A → D) (H : I → A → ℝ) (v : I → ℝ)
    (hv : ∀ i, ∀ g : D → ℝ, Fintype.card A * v i ≤ ∑ a, (H i a - g (F i a)) ^ 2)
    (s : Finset I) (g : D → ℝ) :
    Fintype.card (I → A) * ∑ i ∈ s, v i ≤
      ∑ f : I → A, (∑ i ∈ s, H i (f i) - g (∑ i ∈ s, F i (f i))) ^ 2 := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty =>
    simp only [sum_empty, mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  | @insert i s hi ih =>
    let R (f : I → A) := (∑ j ∈ insert i s, H j (f j) -
      g (∑ j ∈ insert i s, F j (f j))) ^ 2
    have he : ∑ f : I → A, ∑ a : A, R (Function.update f i a) =
        (∑ f : I → A, R f) * (Fintype.card A:ℝ) := by
      have e := Equiv.sum_comp (exchange i) (fun p : (I → A) × A => R p.1)
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
      simp only [exchange,Equiv.coe_fn_mk, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at e
      rw [e,mul_comm]
    have h := Groups.product (X := I → A) (Y := A)
      (F := fun f => ∑ j ∈ s, F j (f j)) (A := fun f => ∑ j ∈ s, H j (f j)) ih (hv i) g
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < Fintype.card A from Nat.cast_pos.mpr Fintype.card_pos)
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · rw [sum_insert hi]
      ring
    · change _ = (∑ f, R f) * _
      rw [← he]
      refine sum_congr rfl fun f _ => sum_congr rfl fun a _ => ?_
      have hv' (j) (hj : j ∈ s) : Function.update f i a j = f j :=
        Function.update_of_ne (by rintro rfl; exact hi hj) _ _
      unfold R
      rw [sum_insert hi,sum_insert hi, Function.update_self]
      rw [sum_congr (s₁ := s) (s₂ := s) (f := fun j => H j (Function.update f i a j)) rfl
            (g := fun j => H j (f j)) (fun j hj => by rw [hv' j hj]),
          sum_congr (s₁ := s) (s₂ := s) (f := fun j => F j (Function.update f i a j)) rfl
            (g := fun j => F j (f j)) (fun j hj => by rw [hv' j hj])]
      rw [add_comm (H i a),add_comm (F i a)]

end Product

variable {n M : ℕ} [NeZero n]

theorem variance_layers (M : ℕ) (m : Mask n) :
    ∑ z : ZMod n, Planar.condVariance M (restrict m (false,z)) ≤ condVariance M m := by
  let v : Layer n → ℝ := fun l => if l.1 then 0 else Planar.condVariance M (restrict m l)
  let F : Layer n → Planar.Coins n M → Vertex n → ℤ := fun l a =>
    extend l (Planar.divergence (Planar.current (restrict m l) a))
  have hv (l : Layer n) (g : (Vertex n → ℤ) → ℝ) :
      Fintype.card (Planar.Coins n M) * v l ≤ ∑ a : Planar.Coins n M,
        (flux m l a - g (F l a))^2 := by
    cases hb : l.1
    · simpa only [v,flux,hb,Bool.false_eq_true,ite_false,F] using
        (BoseGas2D.Gas.Choice.condVariance_mul_le (M := M) (restrict m l) (fun d => g (extend l d)))
    · simp only [v,hb,ite_true,mul_zero]
      exact sum_nonneg fun _ _ => sq_nonneg _
  have hs : ∑ l, v l = ∑ z, Planar.condVariance M (restrict m (false,z)) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp [v]
  have hc : (0:ℝ) < Fintype.card (Coins n M) := Cubic.Currents.total_pos
  refine (le_div_iff₀ hc).mpr ?_
  rw [mul_comm,← Fintype.card_congr (pack n M),← Equiv.sum_comp (pack n M),← hs]
  refine (risk_sum F (fun l => flux m l) v hv Finset.univ
    (Cubic.Currents.sectorMean M m)).trans_eq ?_
  refine sum_congr rfl fun f _ => ?_
  change _ = (currentTransport (current m (pack n M f)) -
    Cubic.Currents.sectorMean M m (divergence (current m (pack n M f)))) ^ 2
  rw [transport_pack,divergence_pack]

end Bulk.Layers
