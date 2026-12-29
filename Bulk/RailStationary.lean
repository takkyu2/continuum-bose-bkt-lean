module

public import Bulk.RailMean

/-! # The conditional average has exactly the original integral -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}


omit [NeZero k]

lemma Bounded.keep (h : Bounded D r) (c : ι → Paint) (a : ι → Bool)
    (F : Perm ι → ℝ≥0∞) :
    (∑ π, mass D r π c a * average D π c a F) = ∑ π, mass D r π c a * F π := by
  have he (π : Perm ι) :
      mass D r π c a * average D π c a F = ∑ σ, exchange D r π σ c a * F σ := by
    simp only [exchange,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
      average,← mul_sum,mul_assoc]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_mul]
  simp_rw [h.reverse (σ:=σ),marginal]

lemma Bounded.identity (h : Bounded D r) (F : Perm ι → ℝ≥0∞) :
    (∑ π, ∑ c, ∑ a, mass D r π c a * average D π c a F) =
      ∑ π, total D π * F π := by
  have hr (g : Perm ι → (ι → Paint) → (ι → Bool) → ℝ≥0∞) :
      (∑ π, ∑ c, ∑ a, g π c a) = ∑ c, ∑ a, ∑ π, g π c a := by
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_comm
  rw [hr]
  simp_rw [h.keep]
  rw [← hr]
  refine sum_congr rfl fun π _ => ?_
  have hw := Route.draw_unit (w:=palette D r π) (fun i => h.unit _ _)
  simp_rw [← sum_mul,h.bits]
  rw [← mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun c _ => hw.nn c),hw.prob,
    ENNReal.ofReal_one,mul_one]

end Bulk.Rail
