module

public import Bulk.TwistLoss

/-! # Exponential accuracy from uniform sparse laws in a plane -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {n M : ℕ} [NeZero n] {p d : ℝ}

open Bulk.Cubic BoseGas2D.Gas.Phase

def tail (T : ℝ) (b n : ℕ) := Real.exp (-((b*(n/2) : ℕ):ℝ)/T) / 2

omit [NeZero n] in
lemma stack_small {T : ℝ} (b : ℕ) (hn : 2 ≤ n) :
    (8*(Real.exp (-(b:ℝ)/T)/16))^(n/2) ≤ tail T b n := by
  rw [show 8*(Real.exp (-(b:ℝ)/T)/16) = Real.exp (-(b:ℝ)/T) / 2 by ring,
    div_pow,← Real.exp_nat_mul]
  unfold tail
  rw [show (↑(n/2):ℝ) * (-(b:ℝ)/T) = -((b*(n/2):ℕ):ℝ)/T by push_cast; ring]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (le_self_pow₀ (by norm_num) (by omega))

theorem charge_mean :
    ∃ (M : ℕ) (p : ℝ), 1 ≤ M ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ (T : ℝ) (C : ℕ), ∃ n₀ : ℕ, ∀ (b : ℕ) (n : ℕ) [NeZero n], n₀ ≤ n →
        ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
          ∀ (z : Space) (a : Fin 3), |z a| ≤ 1/2 →
            (1-tail T C n) * (1-rate (pole z a) ^ (b*(n/2))) ≤ ∫ m, charge M b z a m ∂μ := by
  obtain ⟨M,p,hM,hp,hp1,h⟩ := most_damped
  refine ⟨M,p,hM,hp,hp1,fun T C => ?_⟩
  let d := Real.exp (-(C:ℝ)/T)/16
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨k,hk⟩ := h d hd
  refine ⟨max 2 k,fun b n _ hn μ _ hμ z a hz => ?_⟩
  have hz' : |pole z a 0| ≤ 1/2 := by simpa using hz
  let bad := {m : Mask n | ¬good M z a m}
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hb : μ.real bad ≤ tail T C n := by
    refine (sparse_stack (view a) (view_inj a) {m | ¬damp M (pole z a) m (rate (pole z a))}
      hn₂ hp hd hμ (fun ν _ hν => (hk n ((le_max_right _ _).trans hn) ν hν _ hz').le)).trans
      (stack_small C hn₂)
  have hm : MeasurableSet bad := (Set.toFinite _).measurableSet
  have he : charge M b z a (n := n) = badᶜ.indicator (fun _ => 1 - rate (pole z a) ^ (b*(n/2))) := by
    ext m
    simp [Set.indicator,charge,bad]
  rw [he,integral_indicator_const _ hm.compl,smul_eq_mul,probReal_compl_eq_one_sub hm]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hb _)
    (sub_nonneg.mpr (pow_le_one₀ (rate_bounds hz').1 (rate_bounds hz').2))

end Bulk.Vector
