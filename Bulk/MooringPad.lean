module

public import Bulk.BrookSmooth
public import Bulk.BrookShift

/-! # Volume and Hilbert-Schmidt bounds for powers of a localized operator -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Mooring
open MeasureTheory Finset
open scoped ENNReal Nat
open Chessboard RareArms Brook
variable {μ : Measure Space} [SigmaFinite μ] {A B : Ker μ}
    {x y z o : Space} {f : Space → ℝ≥0∞}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V W C D E : ℝ≥0∞}
    {v : Space → ℝ≥0∞}


def row (A : Ker μ) (x : Space) := ∫⁻ y, A.1 x y ∂μ
def sumAll (A : Ker μ) := ∫⁻ x, row A x ∂μ

lemma row_meas (A : Ker μ) : Measurable (row A) := A.2.lintegral_prod_right'

lemma symm (hA : star A = A) (x y : Space) : A.1 x y = A.1 y x := by
  rw [← star_apply A y x,hA]

lemma row_mul (A B : Ker μ) (x : Space) :
    row (A*B) x = ∫⁻ y, A.1 x y * row B y ∂μ := by
  simp only [row,Chessboard.mul_apply]
  rw [lintegral_lintegral_swap (((A.measurable_comp measurable_const measurable_snd).mul
    (B.measurable_comp measurable_snd measurable_fst)).aemeasurable)]
  exact lintegral_congr fun y => lintegral_const_mul _ (B.measurable_comp measurable_const measurable_id)

lemma mass_square (hA : star A = A) :
    sumAll (A*A) = ∫⁻ x, row A x * row A x ∂μ := by
  simp_rw [sumAll,row_mul]
  rw [lintegral_lintegral_swap ((A.2.mul ((row_meas A).comp measurable_snd)).aemeasurable)]
  refine lintegral_congr fun y => ?_
  erw [lintegral_mul_const _ (A.measurable_comp measurable_id measurable_const)]
  exact congrArg (· * _) (lintegral_congr fun x => symm hA x y)

structure Pad (A : Ker μ) (f : Space → ℝ≥0∞) (V : ℝ≥0∞) : Prop where
  meas : Measurable f
  size : ∫⁻ x, f x * f x ∂μ ≤ V
  hits : ∀ x y, f x * A.1 x y = A.1 x y

lemma Pad.mul (h : Pad A f V) (B : Ker μ) : Pad (A*B) f V := by
  refine ⟨h.meas,h.size,fun x y => ?_⟩
  erw [Chessboard.mul_apply,← lintegral_const_mul _ ((A.measurable_comp measurable_const
    measurable_id).mul (B.measurable_comp measurable_id measurable_const))]
  exact lintegral_congr fun z => by rw [Pi.mul_apply,id_eq,← mul_assoc,h.hits]

lemma Pad.amplify (h : Pad A f V) (hA : star A = A) :
    sumAll A ^ 2 ≤ V * sumAll (A*A) := by
  rw [mass_square hA]
  refine le_trans ?_ (mul_le_mul_left h.size _)
  refine le_trans (le_of_eq ?_) (sq_lintegral_mul_le μ h.meas (row_meas A))
  refine congrArg (· ^ 2) (lintegral_congr fun x => ?_)
  erw [row,← lintegral_const_mul _ (A.measurable_comp measurable_const measurable_id)]
  exact lintegral_congr fun y => (h.hits x y).symm

lemma Pad.close (h : Pad A f V) (hA : star A = A) :
    sumAll (A*A) ≤ V * trace (A*A) := by
  erw [mass_square hA,trace,← lintegral_const_mul _ ((A*A).measurable_comp measurable_id measurable_id)]
  refine lintegral_mono fun x => ?_
  rw [Chessboard.mul_apply,← sq]
  simp only [id_eq]
  rw [lintegral_congr (μ:=μ) (f:=fun z => A.1 x z * A.1 z x)
    (fun z => congrArg (A.1 x z * ·) (symm hA z x))]
  refine le_trans ?_ (mul_le_mul_left h.size _)
  refine le_trans (le_of_eq ?_) (sq_lintegral_mul_le μ h.meas (A.measurable_comp measurable_const measurable_id))
  refine congrArg (· ^ 2) (lintegral_congr fun y => ?_)
  rw [symm hA x y,h.hits]

end Bulk.Mooring
