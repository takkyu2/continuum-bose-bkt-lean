module

public import Bulk.GemLaw

/-! # Uniform stick breaking and the ranking of its independent tail -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}
open MeasureTheory
open scoped unitInterval


def residual (u : Stream) (n : ℕ) := ∏ i ∈ range n, (1-(u i:ℝ))

def sticks (u : Stream) (n : ℕ) := (u n:ℝ) * residual u n

lemma residual_nn (u : Stream) (n : ℕ) : 0 ≤ residual u n :=
  prod_nonneg fun _ _ => sub_nonneg.mpr (u _).2.2

lemma sticks_nn (u : Stream) (n : ℕ) : 0 ≤ sticks u n :=
  mul_nonneg (u _).2.1 (residual_nn _ _)

lemma sticks_mass (u : Stream) (n : ℕ) :
    ∑ i ∈ range n, sticks u i = 1 - residual u n := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    rw [sum_range_succ,ih,sticks,residual,residual,prod_range_succ]
    ring

lemma sticks_profile (u : Stream) : Profile (sticks u) := by
  have h (n : ℕ) : ∑ i ∈ range n, sticks u i ≤ 1 := by
    rw [sticks_mass];exact sub_le_self _ (residual_nn _ _)
  exact ⟨sticks_nn u,summable_of_sum_range_le (sticks_nn u) h,
    Real.tsum_le_of_sum_range_le (sticks_nn u) h⟩

lemma sticks_cons (p : I × Stream) :
    sticks (cons p) = front (p.1:ℝ) (sticks p.2) := by
  funext i
  cases i with
  | zero => simp [sticks,cons,residual,front]
  | succ i =>
    simp only [sticks,cons,residual,prod_range_succ',front]
    ring

lemma ranked_cons (p : I × Stream) :
    rank (sticks (cons p)) = rank (front (p.1:ℝ) (rank (sticks p.2))) := by
  rw [sticks_cons]
  let e : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
  have h := sticks_profile p.2
  refine prepend (h.front_valid p.1.2) h 0 e (fun i => Nat.succ_ne_zero _) (fun _ => rfl) ?_
  rintro (_|k) _ hn
  · exact False.elim (hn rfl)
  exact ⟨k,rfl⟩

end Bulk.PD
