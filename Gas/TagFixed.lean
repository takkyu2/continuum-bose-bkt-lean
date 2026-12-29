module

public import Gas.TagBounds

/-! # Every finite cycle length has a positive probability uniform in volume -/

public section

open Finset
open scoped Nat

namespace BoseGas2D.Gas

namespace Tag
open Disk
variable {ρ L T : ℝ} {N k : ℕ}

theorem cost_iter {P : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (k : ℕ)
    (h : ∀ i < k, ((i+1 : ℕ) : ℝ) * P (i+1) ≤ A * P i) :
    (k ! : ℝ) * P k ≤ A ^ k * P 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,mul_comm _ (k ! : ℝ),mul_assoc,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h k (by omega)) (by positivity)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega))) hA)

theorem cost_power {P : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (k : ℕ) (hP : 0 ≤ P 0)
    (h : ∀ i < k, ((i+1 : ℕ) : ℝ) * P (i+1) ≤ (A*k) * P i) :
    P k ≤ (A * Real.exp 1) ^ k * P 0 := by
  have hk : (0 : ℝ) < (k ! : ℕ) := by exact_mod_cast k.factorial_pos
  have hb : (k : ℝ)^k / k ! ≤ Real.exp k :=
    (single_le_sum (f := fun i => (k : ℝ)^i / i !) (fun i _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k+1))
  rw [mul_pow,← Real.exp_nat_mul,mul_one]
  refine (le_div_iff₀' hk).mpr (cost_iter (by positivity) k h) |>.trans ?_
  rw [mul_pow,show A^k * (k : ℝ)^k * P 0 / k ! = A^k * ((k : ℝ)^k / k !) * P 0 by ring]
  gcongr

theorem reverse (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T)
    (hn : ρ/2 * L^2 ≤ (N : ℝ)) (hk : k ≤ N) :
    partition ρ L T N ≤ ((1 + 8 * (T+1)/ρ) * Real.exp 1)^k * partition ρ L T (N-k) := by
  have hL0 := one_pos.trans_le hL
  have hρ0 := one_pos.trans_le hρ
  let P := fun i => partition ρ L T (N-k+i)
  have hP (i : ℕ) : 0 ≤ P i := (partition_pos hρ hL0 hT _).le
  have he : partition ρ L T N = P k := by unfold P; rw [Nat.sub_add_cancel hk]
  rw [he]
  change P k ≤ _ * P 0
  refine cost_power (by positivity) k (hP 0) fun i hi => ?_
  let a : ℝ := ((N-k+i+1 : ℕ) : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hu : ((i+1 : ℕ) : ℝ) * (N : ℝ) ≤ k * a := by
    have hx : (N : ℝ) = (N-k : ℕ) + (k : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hk).symm
    have hy : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    calc
      _ = ((i+1 : ℕ) : ℝ) * ((N-k : ℕ) + (k : ℝ)) := by rw [← hx]
      _ ≤ k * a := by
        unfold a
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α := ℝ) (N-k))]
  have hl : L^2 * ((i+1 : ℕ) : ℝ) ≤ 2 * k * a / ρ := by
    rw [le_div_iff₀ hρ0]
    linarith only [hu, mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) (i+1))]
  have hcoef : ((i+1 : ℕ) : ℝ) * (L^2 * (4 * (T+1)) + ((N-k+i : ℕ) : ℝ)) ≤
      a * ((1+8*(T+1)/ρ) * k) := by
    have hy : ((i+1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi
    have hx : ((N-k+i : ℕ) : ℝ) ≤ a := Nat.cast_le.mpr (by omega)
    have hs := mul_le_mul hy hx (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 4 * (T+1))
    rw [mul_add,mul_comm _ (L^2 * _),mul_right_comm _ (4 * _)]
    exact (add_le_add hmul hs).trans_eq (by ring)
  apply le_of_mul_le_mul_left _ ha
  rw [mul_left_comm,← mul_assoc a]
  refine (mul_le_mul_of_nonneg_left (reverse_step hρ hL hT (N-k+i)) (by positivity :
    0 ≤ ((i+1 : ℕ) : ℝ))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef (hP i)

end Tag

open Tag in
theorem Disk.length_lower {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T)
    (n k : ℕ) (L : ℝ) (hL : 1 ≤ L) (hn : ρ/2 * L^2 ≤ ((n+1 : ℕ) : ℝ))
    (hN : ((n+1 : ℕ) : ℝ) ≤ 2 * ρ * L^2) (hk : 1 ≤ k) (hkn : k ≤ n+1) :
    cycleBase ρ T 2 k / (2 * ρ * ((1 + 8 * (T+1)/ρ) * Real.exp 1)^k) ≤
      tagMean ρ L T n (fun l => if l = k then 1 else 0) := by
  have hL0 := one_pos.trans_le hL
  have hρ0 := one_pos.trans_le hρ
  have hZ : 0 < partition ρ L T (n+1) := partition_pos hρ hL0 hT _
  have hb := cycleBase_pos (ρ := ρ) (R := 2) hT hk
  have h1 := (between hρ hL hT hk hkn hN).1
  have h2 := Tag.reverse hρ hL hT hn hkn
  let D := ((1 + 8 * (T+1)/ρ) * Real.exp 1)^k
  let x := cycleBase ρ T 2 k / (2 * ρ * D)
  have hD : 0 < D := by unfold D; positivity
  have hx : 0 < x := by unfold x; positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n+1 : ℕ) : ℝ) * partition ρ L T (n+1))
  rw [mul_assoc _ (partition ρ L T _),mul_assoc _ _ (tagMean _ _ _ _ _),
    mul_comm (partition ρ L T _) (tagMean _ _ _ _ _)]
  refine le_trans ?_ h1
  refine (mul_le_mul hN (mul_le_mul_of_nonneg_right h2 hx.le)
    (mul_pos hZ hx).le (by positivity)).trans_eq ?_
  change 2 * ρ * L^2 * (D * _ * x) = _
  unfold x
  field_simp

end BoseGas2D.Gas
