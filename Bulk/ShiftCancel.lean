module

public import Gas.DetectMany
public import Gas.Bundles

/-! # A finite average annihilating any prescribed list of nonzero real frequencies -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate
open BoseGas2D.Gas.Phase

open Planar

lemma half : wave (-1/2) = -1 := by
  rw [wave,TurnExp.eTurn_coe,show 2 * Real.pi * -(-1/2) = Real.pi by ring, Complex.exp_pi_mul_I]

lemma star_wave (x : ℝ) : conj (wave x) = wave (-x) := by
  rw [wave,wave,← TurnExp.eTurn_neg,AddCircle.coe_neg,neg_neg,neg_neg]

lemma annihilate (S : Finset ℝ) (hS : 0 ∉ S) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (t : ι → ℝ),
      ∀ u ∈ S, ∑ i, wave (u * t i) = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,inferInstance,0,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨hne,hS⟩ := not_or.mp ((Finset.mem_insert).not.mp hS)
    obtain ⟨ι,fi,ne,t,ht⟩ := ih hS
    let x := (-1/2)/a
    refine ⟨ι × Bool,inferInstance,inferInstance,fun i => t i.1 + (if i.2 then x else 0),?_⟩
    intro u hu
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,Bool.false_eq_true,ite_true,ite_false,mul_add,wave_add,mul_zero,wave_zero,mul_one]
    rcases mem_insert.mp hu with rfl|h
    · have hx : u*x = -1/2 := by unfold x;field_simp [Ne.symm hne]
      simp [hx,half]
    rw [sum_add_distrib,← sum_mul,ht u h,zero_mul,zero_add]

end Bulk.RelayShift
