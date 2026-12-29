module

public import Gas.Arc

/-! # Row-independent flux and cancellation on short closed paths -/

@[expose] public section
noncomputable section
open Finset Equiv

namespace BoseGas2D.Gas.Seam
open Planar

variable {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]

def up (π : Perm ι) (A Y : ι → Vertex n) (i : ι) (b : ZMod n) : ℤ :=
  ∑ j ∈ orbit π i,
    (walk (A j).2 (Y j).2 b + walk (Y j).2 (A (π j)).2 b)

theorem walk_bound (x y : Vertex n) :
    ∑ b, |(walk x.2 y.2 b : ℝ)| ≤ (supDist y x : ℝ) := by
  rw [walk_sum,supDist_def]
  exact Nat.cast_le.mpr (le_max_right _ _)

variable (π : Perm ι) (A Y : ι → Vertex n) (i : ι)

theorem up_bound : ∑ b, |(up π A Y i b : ℝ)| ≤ (size π A Y i : ℝ) := by
  unfold size up
  simp only [Int.cast_sum,Int.cast_add,Nat.cast_sum]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => (sum_le_sum fun b _ => abs_add_le _ _).trans ?_
  rw [sum_add_distrib,stepCount,Nat.cast_add]
  exact add_le_add (walk_bound _ _) (walk_bound _ _)

theorem up_eq (b : ZMod n) : up π A Y i b = up π A Y i 0 := by
  have he (x : ZMod n) : up π A Y i (x+1) = up π A Y i x := by
    have hu (y : ZMod n) : up π A Y i y - up π A Y i (y-1) = 0 := by
      unfold up
      rw [← sum_sub_distrib]
      have h (j : ι) :
          walk (A j).2 (Y j).2 y + walk (Y j).2 (A (π j)).2 y -
          (walk (A j).2 (Y j).2 (y-1) + walk (Y j).2 (A (π j)).2 (y-1)) =
            pt (A j).2 y - pt (A (π j)).2 y := by
        linarith [walk_diff (A j).2 (Y j).2 y,walk_diff (Y j).2 (A (π j)).2 y]
      simp_rw [h]
      rw [sum_sub_distrib,orbit_sum π i (fun j => pt (A j).2 y),sub_self]
    simpa using sub_eq_zero.mp (hu (x+1))
  have h (k : ℕ) : up π A Y i (k : ZMod n) = up π A Y i 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,he,ih]
  simpa using h b.val

theorem up_zero (hsize : size π A Y i < n) (b : ZMod n) : up π A Y i b = 0 := by
  by_contra h
  have h1 : (1:ℝ) ≤ |(up π A Y i b : ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |up π A Y i b| by have := abs_pos.mpr h; omega)
  have h2 : ∀ x, up π A Y i x = up π A Y i b :=
    fun x => (up_eq _ _ _ _ _).trans (up_eq _ _ _ _ _).symm
  have h3 := up_bound π A Y i
  have hl : (n : ℝ) ≤ (size π A Y i : ℝ) := by
    calc
      _ = ∑ _ : ZMod n, (1 : ℝ) := by simp [ZMod.card]
      _ ≤ _ := (sum_le_sum fun x _ => show (1:ℝ) ≤ |(up π A Y i x : ℝ)| by rw [h2]; exact h1).trans h3
  exact hsize.not_ge (Nat.cast_le.mp hl)

end BoseGas2D.Gas.Seam
