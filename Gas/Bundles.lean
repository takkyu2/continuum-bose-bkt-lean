module

public import Gas.Test
public import Gas.Coins
public import Gas.DetectMany

/-!
# Circular prediction loss and independent bundles

Scalar losses from the different bundles cannot be added. Their
conditional characteristic functions contract multiplicatively.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace BoseGas2D.Gas.Phase

open Planar

variable {n M : ℕ} [NeZero n]

theorem wave_zero : wave 0 = 1 := by simp [wave, TurnExp.eTurn_zero]

@[fun_prop] theorem wave_continuous : Continuous wave := by
  unfold wave
  simp only [TurnExp.eTurn_coe]
  fun_prop

def best (c : ℂ) : ℝ := -(c.arg / (2 * Real.pi))

@[fun_prop] theorem best_measurable : Measurable best :=
  (Complex.measurable_arg.div_const _).neg

theorem best_eq (c : ℂ) : c * wave (-best c) = ‖c‖ := by
  have h := Real.pi_pos
  have he : (‖c‖ : ℂ) * wave (best c) = c := by
    rw [wave,TurnExp.eTurn_coe, show 2 * Real.pi * -best c = c.arg by
      rw [best,neg_neg]; field_simp]
    exact Complex.norm_mul_exp_arg_mul_I c
  calc c * wave (-best c) = (‖c‖ : ℂ) * wave (best c) * wave (-best c) :=
        by rw [he]
    _ = _ := by rw [mul_assoc, ← wave_add, add_neg_cancel, wave_zero, mul_one]

def loss (r : ℝ) : ℝ := 1 - (wave r).re

@[fun_prop] theorem measurable_loss : Measurable loss := by
  unfold loss
  fun_prop

theorem loss_nonneg (r : ℝ) : 0 ≤ loss r :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (norm_wave _))

theorem loss_sum {X : Type} (S : Finset X) (H : X → ℝ) (b : ℝ) :
    ∑ x ∈ S, loss (H x - b) =
      S.card - ((∑ x ∈ S, wave (H x)) * wave (-b)).re := by
  simp [loss,sub_eq_add_neg,wave_add,sum_mul,Complex.re_sum,sum_add_distrib]

theorem loss_min {X : Type} (S : Finset X) (H : X → ℝ) :
    ∃ a : ℝ, ∀ b, ∑ x ∈ S, loss (H x - a) ≤ ∑ x ∈ S, loss (H x - b) := by
  refine ⟨best (∑ x ∈ S, wave (H x)),fun b => ?_⟩
  rw [loss_sum,loss_sum,best_eq,Complex.ofReal_re,sub_le_sub_iff_left]
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_wave,mul_one])

theorem damp_add {i j : ℕ} {z : Plane} {m : Mask n} {q r : ℝ}
    (hi : damp i z m q) (hj : damp j z m r) (hr : 0 ≤ r) : damp (i+j) z m (q*r) := by
  intro g hg
  rw [← Fintype.card_congr (Groups.join n i j), ← Equiv.sum_comp (Groups.join n i j)]
  have he := Contracts.product hi hj hr g hg
  simp only [Fintype.sum_prod_type,ph,Groups.current_join,flux_add,wave_add,Groups.div_add] at he ⊢
  exact he

theorem damp_many {z : Plane} {m : Mask n} (hz : |z 0| ≤ 1/2)
    (h : damp M z m (rate z)) (b : ℕ) : damp (M*b) z m (rate z ^ b) := by
  induction b with
  | zero => rw [pow_zero]; exact damp_one _ _ _
  | succ b ih =>
    rw [Nat.mul_succ,pow_succ]
    exact damp_add ih h (rate_bounds hz).1

open Classical in
def charge (M b : ℕ) (z : Plane) (m : Mask n) : ℝ :=
  if damp M z m (rate z) then 1 - rate z ^ b else 0

theorem charge_bounds {z : Plane} (hz : |z 0| ≤ 1/2) (M b : ℕ) (m : Mask n) :
    0 ≤ charge M b z m ∧ charge M b z m ≤ 1 - rate z ^ b := by
  obtain ⟨h₁,h₂⟩ := rate_bounds hz
  have := sub_nonneg.mpr (pow_le_one₀ h₁ h₂ (n := b))
  unfold charge
  split_ifs <;> simp [this]

def angular (M b : ℕ) (z : Plane) (hz : |z 0| ≤ 1/2) : Test (M*b) where
  z := z
  jump _ _ := 0
  still _ := rfl
  pay := loss
  meas := measurable_loss
  nonneg := loss_nonneg
  zero := by simp [loss,wave_zero]
  minimum := loss_min
  budget := charge M b z
  pos m := (charge_bounds hz M b m).1
  valid := by
    intro n _ m g
    simp only [lineSum,zero_mul,sum_const_zero,add_zero]
    unfold charge
    split_ifs with h
    · have he := damp_many hz h b (fun d => wave (-g d)) (fun d => norm_wave _)
      rw [Complex.re_sum] at he
      simp only [ph] at he
      simp only [loss,sub_eq_add_neg,wave_add,sum_add_distrib,sum_neg_distrib,sum_const,card_univ,
        nsmul_eq_mul,mul_one]
      linarith
    · rw [mul_zero]
      exact sum_nonneg fun _ _ => loss_nonneg _

theorem charge_mean :
    ∃ (M : ℕ) (p : ℝ), 1 ≤ M ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
        ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
          ∀ (z : Plane), |z 0| ≤ 1/2 → ∀ b : ℕ,
            (1-δ) * (1-rate z ^ b) ≤ ∫ m, charge M b z m ∂μ := by
  obtain ⟨M,p,hM,hp,hp1,h⟩ := most_damped
  refine ⟨M,p,hM,hp,hp1,fun δ hδ => ?_⟩
  obtain ⟨k,hk⟩ := h δ hδ
  refine ⟨k,fun n _ hn μ _ hμ z hz b => ?_⟩
  let B := {m : Mask n | ¬ damp M z m (rate z)}
  have hm : MeasurableSet B := (Set.toFinite _).measurableSet
  have he : charge M b z (n := n) = Bᶜ.indicator (fun _ => 1 - rate z ^ b) := by
    classical
    ext m
    simp [Set.indicator,charge,B]
  rw [he,integral_indicator_const _ hm.compl,smul_eq_mul,probReal_compl_eq_one_sub hm]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hk n hn μ hμ z hz).le _)
    (sub_nonneg.mpr (pow_le_one₀ (rate_bounds hz).1 (rate_bounds hz).2))

end BoseGas2D.Gas.Phase
