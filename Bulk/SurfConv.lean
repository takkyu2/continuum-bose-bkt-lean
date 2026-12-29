module

public import Bulk.SurfPoly

/-! # Adding one geometric series to a canonical renewal equation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset
open scoped ENNReal Nat
variable {ι S Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [MeasurableSpace Ω]
  {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure Ω} [SigmaFinite μ]
  {A B : Finset ι} {c u : ℝ≥0∞}

def conv (Z : ℕ → ℝ≥0∞) (u : ℝ≥0∞) (n : ℕ) :=
  ∑ j ∈ range (n+1), u^j * Z (n-j)

lemma conv_step (Z : ℕ → ℝ≥0∞) (u : ℝ≥0∞) (n : ℕ) :
    conv Z u (n+1) = Z (n+1) + u * conv Z u n := by
  rw [conv, sum_range_succ',add_comm,conv,Finset.mul_sum]
  simp only [Nat.sub_zero,pow_zero,one_mul,Nat.add_sub_add_right,pow_succ',mul_assoc]

lemma conv_part (Z : ℕ → ℝ≥0∞) (u : ℝ≥0∞) (n : ℕ) :
    (∑ k ∈ Icc 1 (n+1), u^k * Z (n+1-k)) = u * conv Z u n := by
  rw [show Icc 1 (n+1) = Ico 1 (n+1+1) by ext;simp,Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel,conv,Finset.mul_sum]
  exact sum_congr rfl fun k _ => by rw [Nat.add_comm 1,Nat.add_sub_add_right,pow_succ',mul_assoc]

lemma conv_split (Z w : ℕ → ℝ≥0∞) (u : ℝ≥0∞) (n : ℕ) :
    (∑ k ∈ Icc 1 (n+1), w k * conv Z u (n+1-k)) =
      (∑ k ∈ Icc 1 (n+1), w k * Z (n+1-k)) +
      u * ∑ k ∈ Icc 1 n, w k * conv Z u (n-k) := by
  rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega : 1 ≤ n+1),
    add_right_comm _ (_ * Z _),Finset.mul_sum,← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl (fun k hk => ?_)) ?_
  · have h := (mem_Icc.mp hk).2
    rw [show n+1-k = n-k+1 by omega,conv_step]
    ring
  · simp [conv]

lemma conv_renewal {Z w : ℕ → ℝ≥0∞}
    (h : ∀ n : ℕ, n * Z n = ∑ k ∈ Icc 1 n, w k * Z (n-k)) (u : ℝ≥0∞) (n : ℕ) :
    n * conv Z u n = ∑ k ∈ Icc 1 n, (w k + u^k) * conv Z u (n-k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [conv_split Z (fun k => w k + u^k) u,← ih,conv_step,Nat.cast_succ]
    simp_rw [add_mul,sum_add_distrib]
    rw [← h (n+1),conv_part,Nat.cast_succ]
    ring

end Bulk.Surf
