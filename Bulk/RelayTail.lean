module

public import Bulk.RelaySparse
public import Bulk.RelaySingle

/-! # Exponential tails for the fraction of failed pairs -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset


open MeasureTheory BoseGas2D Cubic Layers

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {n : ℕ} [NeZero n] {p q : ℝ} {μ : Measure (Mask n)} [IsProbabilityMeasure μ]

section
variable [DecidableEq X]

theorem prod_av (f : X → Y → ℝ) (s : Finset X) :
    ∏ i ∈ s, av (f i) = av (fun u : X → Y => ∏ i ∈ s, f i (u i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,ih,av_update i (fun u => ∏ j ∈ insert i s, f j (u j))]
    have h (u : X → Y) (y : Y) :
        ∏ j ∈ insert i s, f j (Function.update u i y j) = f i y * ∏ j ∈ s, f j (u j) := by
      rw [prod_insert hi, Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
    simp_rw [h,av_mul,mul_av]

end

def tiny : ℝ := (Real.exp 8192)⁻¹

theorem tiny_pos : 0 < tiny := by unfold tiny; positivity
theorem tiny_le : tiny ≤ 1 := inv_le_one_of_one_le₀ ((Real.one_le_exp_iff).mpr (by norm_num))

theorem exp_line {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (8192*x) ≤ 1 + Real.exp 8192 * x := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (8192:ℝ))
    (sub_nonneg.mpr hx1) hx (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  rw [mul_comm 8192]
  linarith

theorem exp_product {f : X → Mask n → ℝ} (h : ∀ i m, 0 ≤ f i m)
    (h1 : ∀ i m, f i m ≤ 1)
    (hp : ∀ s : Finset X, (∫ m, ∏ i ∈ s, f i m ∂μ) ≤ tiny^s.card) :
    (∫ m, Real.exp (8192 * ∑ i, f i m) ∂μ) ≤ (2:ℝ)^Fintype.card X := by
  classical
  let g (m : Mask n) (i : X) := Real.exp 8192 * f i m
  have hm (m : Mask n) : Real.exp (8192 * ∑ i, f i m) ≤ ∏ i, (1 + g m i) := by
    rw [mul_sum,Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) (fun i _ => exp_line (h i m) (h1 i m))
  refine (integral_mono (Integrable.of_finite ..) (Integrable.of_finite ..) hm).trans ?_
  simp_rw [prod_one_add]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite ..)]
  refine le_trans (b := ∑ _s ∈ (univ : Finset X).powerset, (1:ℝ)) (sum_le_sum fun s _ => ?_) ?_
  · simp only [g,prod_mul_distrib,prod_const,integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (hp s) (by positivity)) ?_
    rw [← mul_pow, tiny, mul_inv_cancel₀ (Real.exp_pos _).ne',one_pow]
  · simp

theorem tail_single {f : X → Mask n → ℝ}
    (hp : (∫ m, Real.exp (8192 * ∑ i, f i m) ∂μ) ≤ (2:ℝ)^Fintype.card X) :
    μ.real {m | 1/64 < av (fun i => f i m)} ≤ (1/64:ℝ)^Fintype.card X := by
  let B := {m | 1/64 < av (fun i => f i m)}
  have hn : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hi (m) : B.indicator (fun _ => (128:ℝ)^Fintype.card X) m ≤ Real.exp (8192 * ∑ i, f i m) := by
    by_cases hm : m ∈ B
    · rw [Set.indicator_of_mem hm]
      change 1/64 < (∑ i, f i m) / (Fintype.card X : ℝ) at hm
      rw [lt_div_iff₀ hn] at hm
      have h128 : (128:ℝ) ≤ Real.exp 128 := by linarith [Real.add_one_le_exp 128]
      refine (pow_le_pow_left₀ (by norm_num) h128 _).trans ?_
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      linarith
    rw [Set.indicator_of_notMem hm]
    exact (Real.exp_pos _).le
  have hh := (integral_mono (μ := μ) (Integrable.of_finite ..) (Integrable.of_finite ..) hi).trans hp
  rw [integral_indicator_const _ MeasurableSet.of_discrete,smul_eq_mul] at hh
  refine le_trans ((le_div_iff₀ (by positivity)).mpr hh) ?_
  rw [← div_pow]
  norm_num

theorem split_tail (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ tiny*q)
    (her : ErasureBound p μ) {l : X → Layer n} (hl : Function.Injective l)
    {P : X → Y → Mask n → Prop} (hP : ∀ i y, Detect q (l i) (P i y)) :
    μ.real {m | 1/64 < av (fun i => av fun y => loss (P i y m))} ≤ (1/64:ℝ)^Fintype.card X := by
  classical
  let f (i : X) (m : Mask n) := av fun y => loss (P i y m)
  apply tail_single (f := f)
  apply exp_product (fun _ _ => av_nonneg fun _ => loss_nonneg _) (fun _ _ => av_le fun _ => loss_le _)
  intro s
  have he (m : Mask n) : ∏ i ∈ s, av (fun y => loss (P i y m)) =
      av (fun u : X → Y => ∏ i ∈ s, loss (P i (u i) m)) :=
    prod_av (fun i y => loss (P i y m)) s
  simp_rw [he]
  unfold av
  rw [integral_div,integral_finsetSum _ (fun _ _ => Integrable.of_finite ..)]
  exact av_le fun u : X → Y => failure_product hp hq tiny_pos tiny_le hpq her hl (fun i => hP i (u i)) s

end Bulk.Relay
