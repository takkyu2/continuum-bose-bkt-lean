module

public import Gas.Vertical

/-! # A deterministic area estimate with an arbitrary spatial cutoff -/

public section
open Finset Equiv

namespace BoseGas2D.Gas.Seam
open Planar
variable {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]

theorem strip (F : ZMod n → ℝ) (x y : Vertex n) :
    ∑ f : Vertex n, |F f.1 * (walk x.2 y.2 f.2 : ℝ)| ≤
      (∑ b, |F b|) * (supDist y x : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp_rw [abs_mul,← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_left (walk_bound _ _) (by positivity)

variable (π : Perm ι) (A Y : ι → Vertex n) (i : ι)

theorem columns {C : ℝ} {F : ZMod n → ZMod n → ℝ}
    (hA : ∀ j ∈ orbit π i, ∑ b, |F b (A j).1| ≤ C)
    (hY : ∀ j ∈ orbit π i, ∑ b, |F b (Y j).1| ≤ C) :
    ∑ f : Vertex n, |∑ j ∈ orbit π i, (F f.1 (A j).1 * (walk (A j).2 (Y j).2 f.2 : ℝ) +
      F f.1 (Y j).1 * (walk (Y j).2 (A (π j)).2 f.2 : ℝ))| ≤ C * (size π A Y i : ℝ) := by
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm,size,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun j hj => (sum_le_sum fun f _ => abs_add_le _ _).trans ?_
  rw [sum_add_distrib,stepCount,Nat.cast_add,mul_add]
  exact add_le_add
    ((strip (fun b => F b (A j).1) (A j) (Y j)).trans (mul_le_mul_of_nonneg_right (hA j hj)
      (Nat.cast_nonneg _)))
    ((strip (fun b => F b (Y j).1) (Y j) (A (π j))).trans (mul_le_mul_of_nonneg_right (hY j hj)
      (Nat.cast_nonneg _)))

theorem linear (d : ℕ) :
    ∑ f, |height d f π A Y i| ≤ (d : ℝ) * size π A Y i :=
  columns π A Y i (F := fun b x => (window d b x : ℝ)) (fun _ _ => (window_sum d _).le)
    (fun _ _ => (window_sum d _).le)

theorem quadratic (d : ℕ) (hsize : size π A Y i < n) :
    ∑ f, |height d f π A Y i| ≤ 4 * size π A Y i * (size π A Y i : ℝ) := by
  let F (b x : ZMod n) := (window d b x : ℝ) - window d b (A i).1
  have he (f : Vertex n) : height d f π A Y i =
      ∑ j ∈ orbit π i, (F f.1 (A j).1 * (walk (A j).2 (Y j).2 f.2 : ℝ) +
        F f.1 (Y j).1 * (walk (Y j).2 (A (π j)).2 f.2 : ℝ)) := by
    have hp : ((window d f.1 (A i).1 : ℝ) * (up π A Y i f.2 : ℝ)) = 0 := by
      rw [up_zero π A Y i hsize,Int.cast_zero,mul_zero]
    rw [← sub_zero (height _ _ _ _ _ _),← hp]
    unfold height up
    rw [Int.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Int.cast_add,pair,jump,jump]
    unfold F
    ring
  simp_rw [he]
  have hcol (u : Vertex n) (hu : supDist u (A i) ≤ 2 * size π A Y i) :
      ∑ b, |F b u.1| ≤ 4 * size π A Y i := by
    have h : circ (u.1-(A i).1) ≤ 2 * size π A Y i :=
      (le_max_left _ _).trans hu
    refine (window_bound d _ _).trans ?_
    exact_mod_cast (by omega : 2 * circ (u.1-(A i).1) ≤ 4 * size π A Y i)
  exact columns π A Y i (F := F)
    (fun j hj => hcol _ (by have := distance π A Y i hj; omega))
    (fun j hj => hcol _ (detour π A Y i hj))

theorem area {d : ℕ} (hd : d ≤ n) :
    ∑ f, |height d f π A Y i| ≤ 4 * (size π A Y i : ℝ) * min (size π A Y i : ℝ) (d : ℝ) := by
  rcases lt_or_ge (size π A Y i) d with h | h
  · rw [min_eq_left (Nat.cast_le.mpr h.le)]
    exact quadratic π A Y i d (h.trans_le hd)
  · rw [min_eq_right (Nat.cast_le.mpr h)]
    exact (linear π A Y i d).trans (by nlinarith only [show 0 ≤ (d : ℝ) * size π A Y i by positivity])

end BoseGas2D.Gas.Seam
