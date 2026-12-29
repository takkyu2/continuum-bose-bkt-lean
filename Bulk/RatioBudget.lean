module

public import Bulk.RatioMark
public import Gas.Insert

/-! # The available mass decreases by a bounded amount when inserting one path -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Finset BoseGas2D.Gas
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {M : S → S → ℝ≥0∞} {E : S → S → ℝ}

variable {ι : Type} [Fintype ι] {b : ℝ}

lemma budget_finite (h0 : ∀ w y, 0 ≤ E w y) (hfin : (∫⁻ w, M w w ∂ν) ≠ ∞) (v : ι → S) :
    budget ν M E v ≠ ∞ := by
  refine ne_top_of_le_ne_top hfin (lintegral_mono fun w => ?_)
  refine mul_le_of_le_one_right' ?_
  exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (sum_nonneg fun i _ => h0 w _)))

lemma budget_lower (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (h0 : ∀ w w', 0 ≤ E w w')
    (hfin : (∫⁻ w, M w w ∂ν) ≠ ∞) (hb : 0 ≤ b)
    (hmean : ∀ y, ∫⁻ w, M w w * ENNReal.ofReal (E w y) ∂ν ≤
      (∫⁻ w, M w w ∂ν) * ENNReal.ofReal b) (n : ℕ) (v : Fin n → S) :
    (∫⁻ w, M w w ∂ν) * ENNReal.ofReal (Real.exp (-(n * b))) ≤ budget ν M E v := by
  have hD : Measurable fun w => M w w := hM.comp (f:=fun w => (w,w)) (measurable_id.prodMk measurable_id)
  let a := fun w => ∑ i, E w (v i)
  have ha : ∀ i, Measurable fun w => E w (v i) :=
    fun i => hE.comp (f := fun w => (w, v i)) (measurable_id.prodMk measurable_const)
  have hm' : Measurable a := Finset.measurable_fun_sum _ fun i _ => ha i
  have hma : ∫⁻ w, M w w * ENNReal.ofReal (a w) ∂ν ≤
      (∫⁻ w, M w w ∂ν) * ENNReal.ofReal (n * b) := by
    have e : ∀ w, ENNReal.ofReal (a w) = ∑ i, ENNReal.ofReal (E w (v i)) :=
      fun w => ENNReal.ofReal_sum_of_nonneg fun i _ => h0 _ _
    simp_rw [e, Finset.mul_sum]
    erw [lintegral_finsetSum _ fun i _ => hD.mul (ha i).ennreal_ofReal]
    refine (Finset.sum_le_sum (fun i _ => hmean (v i))).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_left_comm]
  have h := Disk.jensen_lower hD hm' (fun w => sum_nonneg fun i _ => h0 _ _)
    (mul_nonneg (Nat.cast_nonneg _) hb) hfin hma
  exact h

lemma budget_change [DecidableEq ι] (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (h0 : ∀ w w', 0 ≤ E w w') (hmean : ∀ y, ∫⁻ w, M w w * ENNReal.ofReal (E w y) ∂ν ≤
      (∫⁻ w, M w w ∂ν) * ENNReal.ofReal b) (v : ι → S) (u : Fin 1 → S) :
    budget ν M E v ≤ budget ν M E (Sum.elim u v) +
      (∫⁻ w, M w w ∂ν) * ENNReal.ofReal b := by
  refine le_trans ?_ (add_le_add le_rfl (hmean (u 0)))
  rw [budget,budget,← lintegral_add_left (price_meas hM hE _)]
  refine lintegral_mono fun w => ?_
  rw [price,price,← mul_add]
  refine mul_le_mul_right ?_ _
  rw [Fintype.sum_sum_type,Fin.sum_univ_one,← ENNReal.ofReal_add (Real.exp_pos _).le (h0 _ _)]
  simp only [Sum.elim_inl,Sum.elim_inr]
  apply ENNReal.ofReal_le_ofReal
  have he := Real.add_one_le_exp (-E w (u 0))
  have ht : Real.exp (-(∑ i, E w (v i))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun i _ => h0 w _))
  rw [neg_add,Real.exp_add]
  nlinarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-(∑ i, E w (v i)))).le,
    mul_le_mul_of_nonneg_left ht (h0 w (u 0))]

end Bulk.AddOne
