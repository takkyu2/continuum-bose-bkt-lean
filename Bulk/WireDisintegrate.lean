module

public import Bulk.WireSlice

/-! # Disintegration over the random set of active edges -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {P R : Finset ι} {w : Perm ι → ℝ}

lemma avg_active (w : Perm ι → ℝ) (P : Finset ι) (F : Finset ι → ℝ) :
    avg (mass w P) F = avg w (fun π => F (active π P)) := by
  simp only [avg,mass,law,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

lemma UnitLaw.ae_le {Ω : Type*} [Fintype Ω] {u : Ω → ℝ} (hu : UnitLaw u) {f g : Ω → ℝ}
    (h : ∀ i, 0 < u i → f i ≤ g i) : avg u f ≤ avg u g := by
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (hu.nn i).eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h i e) e.le

lemma slice_fixed {P R : Finset ι} (w : Perm ι → ℝ) (F : Finset ι → Perm ι → ℝ) :
    avg (slice w P R) (fun π => F (active π P) π) = avg (slice w P R) (F R) := by
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hw : slice w P R π = 0
  · simp [hw]
  · simp only [(slice_support hw).2]

lemma slice_compare (hw : UnitLaw w) (P : Finset ι) (F : Finset ι → Perm ι → ℝ)
    (H : Finset ι → ℝ) (h : ∀ R, 0 < mass w P R → avg (slice w P R) (F R) ≤ H R) :
    avg w (fun π => F (active π P) π) ≤ avg w (fun π => H (active π P)) := by
  rw [← slices hw.nn P, ← avg_active]
  exact (hw.mass P).ae_le fun R hr => (slice_fixed w F).trans_le (h R hr)

lemma slice_bound (hw : UnitLaw w) (P : Finset ι) (F : Finset ι → Perm ι → ℝ)
    {r : ℝ} (h : ∀ R, 0 < mass w P R → avg (slice w P R) (F R) ≤ r) :
    avg w (fun π => F (active π P) π) ≤ r :=
  (slice_compare hw P F (fun _ => r) h).trans (hw.const _).le

end Bulk.Wire
