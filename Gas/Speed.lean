module

public import Gas.MeshMap
public import Gas.DetachGroup
import BoseGas2D.Gas.UnfoldGrid

/-! # An exponential estimate on the number of cells crossed by the detached paths -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam
open Test Planar Unfold

variable {k n m : ℕ} [NeZero k] {u h : ℝ}

theorem distance_le (hu : 1 ≤ u) (x y : Plane) :
    (supDist (site k u y) (site k u x) : ℝ) ≤ ‖y-x‖ + 1 := by
  have h (i : Fin 2) :
      (circ ((squareOf u y i : ZMod k) - (squareOf u x i : ZMod k)) : ℝ) ≤ ‖y-x‖ + 1 := by
    rw [← Int.cast_sub]
    refine (Nat.cast_le.mpr (circ_intCast_le _)).trans ?_
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    have hu0 : 0 < u := one_pos.trans_le hu
    have hh : |y i / u - x i / u| ≤ ‖y-x‖ := by
      rw [← sub_div,abs_div,abs_of_pos hu0]
      refine (div_le_self (abs_nonneg _) hu).trans ?_
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (y-x) i
    unfold squareOf
    rw [abs_le] at hh ⊢
    constructor <;> linarith [hh.1,hh.2,Int.floor_le (x i / u),Int.lt_floor_add_one (x i / u),
      Int.floor_le (y i / u),Int.lt_floor_add_one (y i / u)]
  rw [supDist_def,Nat.cast_max]
  exact max_le (h 0) (h 1)

def speed (h B : ℝ) := 2 * Real.exp (2 + 8*h - B/2)

def cost (T B : ℝ) := 4 * Real.exp (4 + 8/T - B)

theorem speed_pos (h B : ℝ) : 0 < speed h B := by unfold speed; positivity

theorem cost_pos (T B : ℝ) : 0 < cost T B := by unfold cost; positivity

theorem heat_cost (hh : 0 < h) (B d : ℝ) (z : Plane) (hd : d ≤ ‖z‖ + 1) :
    heat h z * Real.exp (2*d - B/2) ≤ speed h B * heat (2*h) z := by
  have he : -‖z‖^2/(4*h) + (2*d-B/2) ≤ 2+8*h-B/2 + -‖z‖^2/(4*(2*h)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hd hh.le,sq_nonneg (‖z‖-8*h)]
  unfold heat speed
  rw [mul_assoc,← Real.exp_add, mul_mul_mul_comm,← Real.exp_add,
    show (2:ℝ)*(4 * Real.pi * (2*h))⁻¹ = (4*Real.pi*h)⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

def length (k : ℕ) [NeZero k] (u : ℝ) (A Y : Fin n → Plane) : ℝ :=
  ∑ i, (supDist (site k u (Y i)) (site k u (A i)) : ℝ)

theorem free_cost (k : ℕ) [NeZero k] (hu : 1 ≤ u) (hh : 0 < h) (B : ℝ) (A Y : Fin n → Plane) :
    free h A Y * ENNReal.ofReal (Real.exp (2*length k u A Y - (n:ℝ)*(B/2))) ≤
      ENNReal.ofReal ((speed h B)^n) * free (2*h) A Y := by
  have he : 2*length k u A Y - (n:ℝ)*(B/2) =
      ∑ i, (2*(supDist (site k u (Y i)) (site k u (A i)) : ℝ) - B/2) := by
    simp [sum_sub_distrib,← mul_sum,length]
  unfold free freeKernel
  rw [he,Real.exp_sum,← ENNReal.ofReal_mul (prod_nonneg fun _ _ => heat_nonneg hh.le _),
    ← ENNReal.ofReal_mul (pow_nonneg (speed_pos _ _).le _),← prod_mul_distrib,
    ← show (∏ _ : Fin n, speed h B) = speed h B ^ n by simp, ← prod_mul_distrib]
  refine ENNReal.ofReal_le_ofReal (prod_le_prod₀ (fun i _ => mul_nonneg
    (heat_nonneg hh.le _) (Real.exp_pos _).le) (fun i _ => ?_))
  exact heat_cost hh B _ _ (distance_le hu _ _)

theorem penalty_block {l : ℕ} [NeZero l] (hu : 0 < u) (B : ℝ) (σ : Perm (Fin m))
    (A Y : Fin l → Plane) (X Z : Fin m → Plane) (w : Fin l → Fin 2 → ℤ) :
    penalty k u B (Sum.inl 0) (sumCongr (finRotate l) σ) (Sum.elim A X) (Sum.elim Y Z) =
      ENNReal.ofReal (Real.exp (2 * length k u A Y - (l:ℝ)*(B/2))) *
      ENNReal.ofReal (Real.exp (2 * length k u Y
        (fun i => A (finRotate l i) + period (k*u) (w i)) - (l:ℝ)*(B/2))) := by
  rw [penalty,expense,Tag.card_block,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  simp only [size,Tag.block,sum_map,stepCount,boxes,Function.Embedding.inl_apply,
    sumCongr_apply,Sum.map_inl,Sum.elim_inl,Nat.cast_sum,Nat.cast_add,sum_add_distrib,
    length,site_shift hu]
  congr 2
  ring

end BoseGas2D.Gas.Seam
