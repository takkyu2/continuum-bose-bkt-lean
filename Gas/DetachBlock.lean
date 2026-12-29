module

public import Gas.Speed
import BoseGas2D.Gas.LoopGasSplit

/-! # The joint cost of a prescribed permutation cycle and its two complementary arcs -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam.Mesh

open Planar Cut
variable (t : Mesh) {k l m : ℕ} [NeZero k] [NeZero l] {u : ℝ}

def early := t.r * t.step

def late := t.back * t.step

theorem early_pos : 0 < t.early := mul_pos (Nat.cast_pos.mpr t.hr) t.pos
theorem late_pos : 0 < t.late := mul_pos (Nat.cast_pos.mpr t.rest) t.pos

theorem times : t.early + t.late = 1/t.T := by
  rw [early,late,← add_mul,← Nat.cast_add,show t.r+t.back=t.j+1 by
    have := t.hj; unfold back; omega,step,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]

theorem speeds (B : ℝ) : speed t.early B * speed t.late B = cost t.T B := by
  rw [speed,speed,cost,mul_mul_mul_comm,← Real.exp_add]
  have hc : (2:ℝ)*2=4 := by norm_num
  rw [hc]
  congr 2
  linear_combination 8 * t.times

def bare (w : Fin l → Fin 2 → ℤ) (A Y : Fin l → Plane) :=
  free (2*t.early) A Y * free (2*t.late) Y (t.endAt (finRotate l) w A)

def link (w : Fin l → Fin 2 → ℤ) (A : Fin l → Plane) :=
  free (2/t.T) A (t.endAt (finRotate l) w A)

omit [NeZero l] in
theorem bare_meas (w : Fin l → Fin 2 → ℤ) (A : Fin l → Plane) :
    Measurable (t.bare w A) :=
  (IsInvariantKernel.measurable_right (free_meas _) _).mul
    (IsInvariantKernel.measurable_left (free_meas _) _)

omit [NeZero l] in
theorem integrate_bare (w : Fin l → Fin 2 → ℤ) (A : Fin l → Plane) :
    ∫⁻ Y, t.bare w A Y = t.link w A := by
  have h1 := t.early_pos
  have h2 := t.late_pos
  unfold bare link
  rw [free_comp (by positivity) (by positivity),← mul_add,t.times,mul_one_div]

theorem path_detach (hL : t.L = k*u) (hu : 1 ≤ u) (B : ℝ) (σ : Perm (Fin m))
    (w : Fin l → Fin 2 → ℤ) (b : Fin m → Fin 2 → ℤ)
    (A Y : Fin l → Plane) (X Z : Fin m → Plane) :
    t.density (sumCongr (finRotate l) σ) (Sum.elim w b) (Sum.elim A X) (Sum.elim Y Z) *
      penalty k u B (Sum.inl 0) (sumCongr (finRotate l) σ) (Sum.elim A X) (Sum.elim Y Z) ≤
    ENNReal.ofReal ((cost t.T B)^l) * t.bare w A Y * t.density σ b X Z := by
  have he : t.endAt (sumCongr (finRotate l) σ) (Sum.elim w b) (Sum.elim A X) =
      Sum.elim (t.endAt (finRotate l) w A) (t.endAt σ b X) := by
    funext i
    cases i <;> rfl
  have hc := penalty_block (k := k) (one_pos.trans_le hu) B σ A Y X Z w
  rw [← hL] at hc
  rw [density,he,hc,bare,density,← t.speeds B,mul_pow,
    ENNReal.ofReal_mul (pow_nonneg (speed_pos _ _).le _)]
  let H := fun (C D : Fin l → Plane) =>
    ENNReal.ofReal (Real.exp (2*length k u C D - (l:ℝ)*(B/2)))
  let U := t.endAt (finRotate l) w A
  let V := t.endAt σ b X
  have h₁ : t.arm t.r (Sum.elim A X) (Sum.elim Y Z) * H A Y ≤
      (ENNReal.ofReal (speed t.early B ^ l) * free (2*t.early) A Y) * t.arm t.r X Z := by
    refine (mul_le_mul_left (t.arm_detach t.hr A Y X Z) _).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_left (free_cost k hu t.early_pos B A Y) _
  have h₂ : t.arm t.back (Sum.elim Y Z) (Sum.elim U V) * H Y U ≤
      (ENNReal.ofReal (speed t.late B ^ l) * free (2*t.late) Y U) * t.arm t.back Z V := by
    refine (mul_le_mul_left (t.arm_detach t.rest Y U Z V) _).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_left (free_cost k hu t.late_pos B Y U) _
  rw [mul_mul_mul_comm]
  exact (mul_le_mul' h₁ h₂).trans_eq (by unfold U V; ring)

end BoseGas2D.Gas.Seam.Mesh
