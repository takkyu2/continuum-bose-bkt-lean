module

public import Gas.AnnulusGain
public import BoseGas2D.Planar.FlowLine

/-! # Integer crossings of a horizontal segment by a vertical-then-horizontal path -/

@[expose] public section
noncomputable section
open Finset

namespace BoseGas2D.Gas.Seam
open Planar RingTest Phase
variable {n : ℕ} [NeZero n]

theorem exact_circ {d : ℕ} (hd : d ≤ n/2) : circ (d : ZMod n) = d := by
  have h := ZMod.natAbs_min_of_le_div_two n (d : ℤ) (d : ZMod n).valMinAbs
    (by simp) (by simpa)
  exact le_antisymm (circ_natCast_le _) (by simpa [circ] using h)

theorem seg_sum (d : ℕ) : ∑ x : ZMod n, (seg d x : ℝ) = d := by
  induction d with
  | zero => simp [seg_zero]
  | succ d h => simp [seg_succ,pt,sum_add_distrib,h]

def window (d : ℕ) (f x : ZMod n) : ℤ := seg d (x-f-1)

theorem window_step (d : ℕ) (f x : ZMod n) :
    window d f (x+1) - window d f x =
      (if x = f then 1 else 0) - if x = f+d then 1 else 0 := by
  rw [window,window,show x+1-f-1=x-f by abel,seg_diff]
  simp [pt,sub_eq_zero,sub_eq_iff_eq_add']

theorem window_sum (d : ℕ) (x : ZMod n) : ∑ f, |(window d f x : ℝ)| = d := by
  refine Eq.trans ?_ (seg_sum (n := n) d)
  refine Fintype.sum_equiv (Equiv.subLeft (x-1)) _ _ fun f => ?_
  simp only [window,Equiv.subLeft_apply,sub_right_comm x 1 f]
  exact abs_of_nonneg (by exact_mod_cast seg_nonneg _ _)

theorem window_move (d : ℕ) (x : ZMod n) :
    ∑ f, |(window d f (x+1) : ℝ) - (window d f x : ℝ)| ≤ 2 := by
  refine le_trans (b := ∑ f : ZMod n, ((if f = x then 1 else 0) +
    if f = x-d then 1 else (0:ℝ))) (sum_le_sum fun f _ => ?_) (by simp [sum_add_distrib]; norm_num)
  rw [← Int.cast_sub,window_step]
  have h : x = f+d ↔ f = x-d := by rw [eq_sub_iff_add_eq,eq_comm]
  simp only [eq_comm (a := x) (b := f),h]
  split_ifs <;> norm_num

theorem window_small (d : ℕ) (a : ZMod n) (s : ℤ) (hs : s = -1 ∨ s = 0 ∨ s = 1) :
    ∑ f, |(window d f a : ℝ) - (window d f (a-(s:ZMod n)) : ℝ)| ≤ 2 := by
  rcases hs with rfl|rfl|rfl
  · simp only [Int.cast_neg,Int.cast_one,sub_neg_eq_add]
    refine le_trans ?_ (window_move d a)
    exact (sum_congr rfl (fun _ _ => abs_sub_comm _ _)).le
  · simp
  · have hw := window_move d (a-1)
    rw [sub_add_cancel] at hw
    simp only [Int.cast_one]
    exact hw

theorem window_bound (d : ℕ) (x y : ZMod n) :
    ∑ f, |(window d f x : ℝ) - (window d f y : ℝ)| ≤ 2 * circ (x-y) := by
  suffices ∀ k : ℕ, ∀ a : ZMod n, circ (a-y) ≤ k →
      ∑ f, |(window d f a : ℝ) - (window d f y : ℝ)| ≤ 2 * k from this _ _ le_rfl
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [sub_eq_zero.mp (circ_eq_zero (by omega : circ (a-y) = 0))]
    simp
  | succ k ih =>
    intro a ha
    obtain ⟨s,hs,hk⟩ := exists_step ha
    rw [sub_right_comm] at hk
    have he := window_small d a s hs
    refine (sum_le_sum fun f _ => abs_sub_le _ (window d f (a-(s:ZMod n)) : ℝ) _).trans ?_
    rw [sum_add_distrib,Nat.cast_succ]
    linarith [ih _ hk]

/-- Signed counts on the positive vertical edges of a shortest route. -/
def walk (x y f : ZMod n) : ℤ :=
  let d := circ (y-x)
  if x+d = y then seg d (f-x) else -seg d (f-y)

omit [NeZero n] in
theorem walk_const (x f : ZMod n) : walk x x f = 0 := by simp [walk,seg_zero,circ_zero]

theorem walk_unit (hn : 2 ≤ n) (x f : ZMod n) :
    walk x (x+1) f = if x=f then 1 else 0 := by
  have h1 : circ (1 : ZMod n) = 1 := by simpa using exact_circ (d := 1) (n := n) (by omega)
  have he (x : ZMod n) : seg 1 x = if x = 0 then 1 else 0 := by
    rw [seg_succ,seg_zero,zero_add,Nat.cast_zero]; rfl
  simp [walk,h1,he,sub_eq_zero,eq_comm]

theorem walk_sum (x y : ZMod n) : ∑ f, |(walk x y f : ℝ)| = circ (y-x) := by
  have he (d : ℕ) (a : ZMod n) : ∑ f, |(seg d (f-a) : ℝ)| = d := by
    refine Eq.trans ?_ (seg_sum (n := n) d)
    exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun f =>
      abs_of_nonneg (by exact_mod_cast seg_nonneg _ _)
  by_cases h : x + (circ (y-x) : ZMod n) = y <;> simp [walk,h,he]

omit [NeZero n] in
theorem walk_diff (x y f : ZMod n) :
    walk x y f - walk x y (f-1) = pt x f - pt y f := by
  have he (a : ZMod n) (d : ℕ) :
      seg d (f-a) - seg d (f-1-a) = pt a f - pt (a+(d : ZMod n)) f := by
    rw [sub_right_comm f 1 a,seg_diff,pt_sub,pt_sub,zero_add,add_comm (d : ZMod n)]
  unfold walk
  dsimp only
  split
  · next h => rw [he,h]
  · next h =>
    have h' : y + (circ (y-x) : ZMod n) = x := by
      let z := (y-x).valMinAbs
      have hz : (z : ZMod n) = y-x := ZMod.coe_valMinAbs _
      have hne : z < 0 := by
        by_contra! h0
        have : (z.natAbs : ZMod n) = y-x := by
          rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h0,hz]
        exact h (by change x + (z.natAbs : ZMod n) = y; rw [this]; abel)
      change y + (z.natAbs : ZMod n) = x
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg hne,Int.cast_neg,hz]
      abel
    rw [neg_sub_neg,← neg_sub,he,h',neg_sub]

end BoseGas2D.Gas.Seam
