module

public import Bulk.WireMean
public import Bulk.WireArc

/-! # Exact identity for arc fluctuations of uniform local routings
For each routing, the cost is the sum of squares over arcs if every cycle
meets a pin, twice the squared score of the unique unmarked cycle if
there is one, and zero if at least two cycles carry no pins.
-/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} {v : ι → V} {w : Perm ι → ℝ} {x : ι → ℝ}

open Classical in
theorem UniformAt.fluctuation (hw : UniformAt v w) (hx : Centered v x) (P : Finset ι) :
    ∑ π, w π * cost π P x =
      ∑ π, if Covered π P then w π * ∑ i, x i ^ 2 else 0 := by
  simp only [cost,mul_sub,mul_left_comm (w _) 2,Finset.sum_sub_distrib,← Finset.mul_sum,
    hw.score hx P]
  simp_rw [← mul_assoc (w _) (cut _ P).det]
  rw [two_mul,add_sub_cancel_right]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs with h
  · rw [det_one h,mul_one]
  · rw [det_zero h,mul_zero,zero_mul]

open Classical in
theorem UniformAt.arcs (hw : UniformAt v w) (hn : ∀ π, 0 ≤ w π) (hx : Centered v x)
    (P : Finset ι) :
    (∑ π, if Covered π P then w π * ∑ i ∈ P, suffix π P x (π i)^2 else 0) ≤
      ∑ π, if Covered π P then w π * ∑ i, x i ^ 2 else 0 := by
  rw [← hw.fluctuation hx]
  refine Finset.sum_le_sum fun π _ => ?_
  split_ifs with h
  · rw [h.cost_eq]
  · exact mul_nonneg (hn _) (cost_nn _ _ _)

lemma Covered.test {π : Perm ι} {P : Finset ι} (h : Covered π P)
    (x f : ι → ℝ) (hf : ∀ i, f (π i) = f i) (hb : ∀ i, |f i| ≤ 1) :
    (∑ i, f i * x i)^2 ≤ P.card * cost π P x := by
  rw [h.balance x f hf,h.cost_eq]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ f (fun i => suffix π P x (π i))).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _i ∈ P, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f i)) (hb i) 2
    _ = _ := by simp

open Classical in
/-- The test may be picked after seeing the cycles. -/
theorem UniformAt.test (hw : UniformAt v w) (hn : ∀ π, 0 ≤ w π) (hx : Centered v x)
    (P : Finset ι) (f : Perm ι → ι → ℝ)
    (hf : ∀ π i, f π (π i) = f π i) (hb : ∀ π i, |f π i| ≤ 1) :
    (∑ π, if Covered π P then w π * (∑ i, f π i * x i)^2 else 0) ≤
      P.card * ∑ π, if Covered π P then w π * ∑ i, x i ^ 2 else 0 := by
  rw [← hw.fluctuation hx, Finset.mul_sum]
  refine Finset.sum_le_sum fun π _ => ?_
  split_ifs with h
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.test x (f π) (hf π) (hb π)) (hn _)
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hn _) (cost_nn _ _ _))

end Bulk.Wire
