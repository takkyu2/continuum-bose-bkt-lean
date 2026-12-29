module

public import Gas.Area

/-! # From an angular test to the truncated tagged length and an exponential remainder -/

@[expose] public section
noncomputable section
open Finset Equiv

namespace BoseGas2D.Gas.Seam
open Planar Phase

theorem loss_linear (r : ℝ) : loss r ≤ 2 * Real.pi * |r| := by
  rw [loss,wave,Planar.eTurn_coe_re]
  have h := Real.abs_cos_sub_cos_le 0 (2 * Real.pi * -r)
  rw [Real.cos_zero,zero_sub,abs_neg,abs_mul,abs_neg,abs_of_pos (by positivity :
    0 < 2 * Real.pi)] at h
  exact (le_abs_self _).trans h

theorem tail_bound {S d l B : ℝ} (hS : 0 ≤ S) (hd : 0 ≤ d) (hl : 1 ≤ l) (hB : 1 ≤ B) :
    S * min S d / l ≤ B^2 * min l d + 2 * Real.exp (2*S - B*l) := by
  have hl0 : 0 < l := by linarith
  have hB0 : 0 < B := by linarith
  by_cases h : S ≤ B*l
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hm : min S d ≤ B * min l d := by
      rw [mul_min_of_nonneg _ _ hB0.le]
      exact min_le_min h (le_mul_of_one_le_left hd hB)
    rw [div_le_iff₀ hl0]
    exact (mul_le_mul h hm (by positivity) (by positivity)).trans_eq (by ring)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (div_le_self (by positivity) hl).trans ?_
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hS).trans ?_
    have he := Real.pow_div_factorial_le_exp S hS 2
    norm_num [Nat.factorial] at he
    linarith [Real.exp_le_exp.mpr (show S ≤ 2*S - B*l by linarith)]

variable {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]

def totalJump (d : ℕ) (f : Vertex n) (π : Perm ι) (A Y : ι → Vertex n) : ℝ :=
  ∑ i, pair d f π A Y i

def expense (B : ℝ) (π : Perm ι) (A Y : ι → Vertex n) (i : ι) : ℝ :=
  Real.exp (2 * (size π A Y i : ℝ) - B * (orbit π i).card)

def capped (d k : ℕ) : ℝ := min (k : ℝ) (d : ℝ)

theorem charge {B : ℝ} (hB : 1 ≤ B) {d : ℕ} (hd : d ≤ n) (π : Perm ι)
    (A Y : ι → Vertex n) (i : ι) :
    ∑ f, |height d f π A Y i / (orbit π i).card| ≤
      4 * (B^2 * capped d (orbit π i).card + 2 * expense B π A Y i) := by
  simp_rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (orbit π i).card),← sum_div]
  refine (div_le_div_of_nonneg_right (area π A Y i hd) (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (tail_bound (by positivity) (by positivity)
    (by exact_mod_cast (Tag.size π i).1) hB) (by norm_num)

theorem loss_bound {B : ℝ} (hB : 1 ≤ B) {d : ℕ} (hd : d ≤ n) (a : ℝ) (π : Perm ι)
    (A Y : ι → Vertex n) :
    ∑ f, loss (a * totalJump d f π A Y) ≤
      8 * Real.pi * |a| * (B^2 * (∑ i, capped d (orbit π i).card) +
        2 * ∑ i, expense B π A Y i) := by
  have he (f : Vertex n) : totalJump d f π A Y =
      ∑ i, height d f π A Y i / (orbit π i).card := (average_orbit π _).symm
  have hu : ∑ f, |totalJump d f π A Y| ≤
      4 * (B^2 * (∑ i, capped d (orbit π i).card) + 2 * ∑ i, expense B π A Y i) := by
    simp_rw [he]
    refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_comm,Finset.mul_sum _ _ (B^2),Finset.mul_sum _ _ 2,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun i _ => charge hB hd π A Y i
  refine (sum_le_sum fun f _ => loss_linear _).trans ?_
  simp_rw [abs_mul,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (abs_nonneg a))
    (by positivity : 0 ≤ 2 * Real.pi)).trans_eq ?_
  ring

end BoseGas2D.Gas.Seam
