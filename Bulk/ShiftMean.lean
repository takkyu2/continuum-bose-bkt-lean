module

public import Bulk.ShiftBudget
public import Bulk.TwistMask

/-! # Enough usable planes in each of three orientations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate

open Bulk.Vector Bulk.Cubic Bulk.FlagMix
open scoped ENNReal

theorem budget_mean :
    ∃ (M : ℕ) (p : ℝ) (k : ℕ), 1 ≤ M ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ (n : ℕ) [NeZero n], k ≤ n →
        ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
          ∀ (z : Space) (u : ℕ), 1/2 ≤ factor (n/6) u →
            share/2 ≤ ∫ m, budget M u z m ∂μ := by
  obtain ⟨M,p,hM,hp,hp1,h⟩ := most_hits
  obtain ⟨k,hk⟩ := h (1/64) (by norm_num)
  refine ⟨M,p,max 2 k,hM,hp,hp1,fun n _ hn μ _ hμ z u hu => ?_⟩
  let B := {m : Mask n | ¬ ready M z m}
  let F (a : Fin 3) := {m : Mask n | ¬ supportedAxis M z m a}
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hs (a : Fin 3) : μ.real (F a) ≤ 1/8 := by
    refine (sparse_stack (view a) (view_inj a) {m | ¬Hits M (pole z a) m}
      hn₂ hp (by norm_num : 0 < (1/64:ℝ)) hμ
      (fun ν _ hν => (hk n ((le_max_right _ _).trans hn) ν hν _).le)).trans ?_
    rw [show (8:ℝ) * (1/64) = 1/8 by norm_num]
    exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hb : μ.real B ≤ 1/2 := by
    have he : B = ⋃ a ∈ (univ:Finset (Fin 3)), F a := by ext m;simp [B,F,ready]
    rw [he]
    exact (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (fun a _ => hs a)).trans
      (by norm_num))
  have hm : MeasurableSet B := (Set.toFinite _).measurableSet
  have he : budget M u z (n:=n) = Bᶜ.indicator (fun _ => share) := by
    ext m
    rw [one_div] at hu
    simp [Set.indicator,budget,B,hu]
  rw [he,integral_indicator_const _ hm.compl,smul_eq_mul,probReal_compl_eq_one_sub hm]
  nlinarith [share_pos]

end Bulk.RelayShift
