module

public import Bulk.CoveNext

/-! # Exact recurrence for an open chain with interactions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Half
open scoped ENNReal Nat
variable {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {n : ℕ}

def total (ν : Measure S) (F : TraceFn S n) (y : S) :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ X, terms F y X ∂Measure.pi fun _ => ν

def shut (ν : Measure S) (F : TraceFn S n) (y : S) :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ X, sumEnd F X y X ∂Measure.pi fun _ => ν

lemma at0 (F : TraceFn S n) (y : S) (X : Vec S n) :
    endAt F y 0 X = sumEnd F X y X := by simp [endAt]

lemma single (F : TraceFn S 0) (y : S) : total ν F y = shut ν F y := by
  simp only [total,sort,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,at0,shut]

lemma off {F : TraceFn S (n+1)} (hs : stable F) (hm : nice F) (y : S) (i : Fin (n+1)) :
    (∫⁻ X, endAt F y i.succ X ∂Measure.pi fun _ => ν) =
      ∫⁻ z, (∫⁻ X, terms (advance F z) y X ∂Measure.pi fun _ => ν) ∂ν := by
  rw [← BoseGas2D.Gas.lintegral_comp_relabel (swap 0 i)]
  simp_rw [relabel hs]
  rw [Unfold.lintegral_pi_cons _ (hm.endAt _ _)]
  exact lintegral_congr fun z => lintegral_congr fun X => onward F z y X

lemma divide {F : TraceFn S (n+1)} (hs : stable F) (hm : nice F) (y : S) :
    total ν F y = shut ν F y + ∫⁻ z, total ν (advance F z) y ∂ν := by
  have hf (n : ℕ) : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc : ((n+1:ℕ):ℝ≥0∞) ≠ 0 := by simp
  simp only [total]
  conv_lhs => arg 2; arg 2; ext X; rw [sort]
  rw [lintegral_finsetSum _ (fun p _ => hm.endAt y p),Fin.sum_univ_succ]
  simp_rw [at0,off hs hm]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add,shut,
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hf _)),Nat.factorial_succ,Nat.cast_mul,
      ENNReal.mul_inv (Or.inl hc) (Or.inl (ENNReal.natCast_ne_top _)),← mul_assoc,
      mul_comm _ ((n ! : ℝ≥0∞)⁻¹),mul_assoc _ _ ((↑(n+1:ℕ)):ℝ≥0∞),
      ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _),mul_one]

end Bulk.Cove
