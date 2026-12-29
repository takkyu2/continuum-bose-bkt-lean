module

public import Gas.Reduced
import BoseGas2D.Gas.ArmsCutShift
import BoseGas2D.Gas.GalerkinKernel

/-! # Common drift of all particles in the exact Dyson series -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas

/-- Component of the total winding along a vector (not necessarily of unit length). -/
def projected {n : ℕ} (z : Plane) (u : Fin n → Fin 2 → ℤ) : ℝ :=
  ∑ k, z k * ∑ i, (u i k : ℝ)

namespace Disk

open Cut

variable {ρ L t : ℝ} {n : ℕ}

def drift (a : Plane) (t : ℝ) : Plane := (-2 * t) • a

def level (a : Plane) (X : Fin n → Plane) : ℝ := ∑ k, a k * ∑ i, X i k

def gain (a : Plane) (t : ℝ) (X Y : Fin n → Plane) : ℝ :=
  Real.exp (level a Y - level a X - n * t * ‖a‖ ^ 2)

theorem drift_combo (a : Plane) (t s : ℝ) : drift a (t - s) + drift a s = drift a t := by
  rw [drift, drift, drift, ← add_smul]
  ring_nf

theorem heat_drift (a : Plane) (t : ℝ) (z : Plane) :
    heat t (z + drift a t) =
      Real.exp ((∑ k, a k * z k) - t * ‖a‖ ^ 2) * heat t z := by
  by_cases ht : t = 0
  · simp [ht, heat]
  rw [heat, heat, mul_left_comm, ← Real.exp_add]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, drift, Real.norm_eq_abs, sq_abs,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  congr 2
  field_simp
  ring

theorem free_drift (a : Plane) (t : ℝ) (X Y : Fin n → Plane) :
    freeKernel t X (fun i => Y i + drift a t) = gain a t X Y * freeKernel t X Y := by
  have h : ∀ i, Y i + drift a t - X i = Y i - X i + drift a t := fun i => by abel
  simp_rw [freeKernel, h, heat_drift, Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, gain, level, level,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [PiLp.sub_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  ring_nf

theorem dyson_add (L ρ : ℝ) (k : ℕ) (t : ℝ) (X Y : Fin n → Plane) (z : Plane) :
    dyson (energy (disk ρ) L 1) k t (fun i => X i + z) (fun i => Y i + z) =
      dyson (energy (disk ρ) L 1) k t X Y :=
  Galerkin.dyson_equiv (MeasurableEquiv.addRight (fun _ => z))
    (measurePreserving_add_right volume (fun _ => z))
    (fun s X Y => ArmsCut.freeKernel_translate s X Y z)
    (fun X => ArmsCut.energy_translate (disk ρ) L 1 X z) k t X Y

theorem dyson_drift (L ρ : ℝ) (a : Plane) (k : ℕ) (t : ℝ) (X Y : Fin n → Plane) :
    dyson (energy (disk ρ) L 1) k t X (fun i => Y i + drift a t) =
      gain a t X Y * dyson (energy (disk ρ) L 1) k t X Y := by
  induction k generalizing t X Y with
  | zero => exact free_drift a t X Y
  | succ k ih =>
    rw [dyson, dyson, mul_neg, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← integral_add_right_eq_self _ (fun _ => drift a s : Fin n → Plane),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun Q => ?_)
    have hd : dyson (energy (disk ρ) L 1) k (t - s) (fun i => Q i + drift a s)
        (fun i => Y i + drift a t) =
        gain a (t - s) Q Y * dyson (energy (disk ρ) L 1) k (t - s) Q Y := by
      rw [← ih]
      have he := dyson_add L ρ k (t - s) Q (fun i => Y i + drift a (t - s)) (drift a s)
      simpa only [add_assoc, drift_combo] using he
    have hg : gain a s X Q * gain a (t - s) Q Y = gain a t X Y := by
      rw [gain, gain, gain, ← Real.exp_add]
      congr 1
      ring
    dsimp only
    rw [show Q + (fun _ => drift a s : Fin n → Plane) = fun i => Q i + drift a s from rfl,
      free_drift, ArmsCut.energy_translate, hd, ← hg]
    ring

theorem plane_drift (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (a : Plane) (X Y : Fin n → Plane) :
    planeKernel (disk ρ) L t X (fun i => Y i + drift a t) =
      gain a t X Y * planeKernel (disk ρ) L t X Y := by
  rw [plane_eq hρ L ht, plane_eq hρ L ht, boundedKernel, boundedKernel, ← tsum_mul_left]
  exact tsum_congr fun k => dyson_drift L ρ a k t X Y

theorem shift_level (a : Plane) (L : ℝ) (X : Fin n → Plane) (g : Move n) :
    level a (move L g X) - level a X = L * projected a g.shift := by
  rw [level, level, ← Finset.sum_sub_distrib, projected, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [move, PiLp.add_apply, Unfold.period_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Equiv.sum_comp g.perm fun i => X i k]
  ring

def boosted (ρ L t : ℝ) (a : Plane) (X : Fin n → Plane) : ℝ≥0∞ :=
  ∑' g : Move n, lifted ρ L t X (move L g X) *
    ENNReal.ofReal (Real.exp (L * projected a g.shift))

theorem boosted_eq (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (a : Plane) (X : Fin n → Plane) :
    boosted ρ L t a X = ENNReal.ofReal (Real.exp (n * t * ‖a‖ ^ 2)) *
      symHeat ρ L t X (fun i => X i + drift a t) := by
  rw [boosted, symHeat, Block.mass, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun g => ?_
  rw [move_add, lifted, lifted, plane_drift hρ L ht, gain, shift_level,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, mul_comm]
  congr 3
  ring

/-- The full trace, with a real exponential tilt on the first winding. -/
def tilted (ρ L t a : ℝ) (X : Fin n → Plane) : ℝ≥0∞ :=
  ∑' g : Move n, lifted ρ L t X (move L g X) *
    ENNReal.ofReal (Real.exp (a * L * ∑ i, (g.shift i 0 : ℝ)))

theorem tilted_eq (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (a : ℝ) (X : Fin n → Plane) :
    tilted ρ L t a X = ENNReal.ofReal (Real.exp (n * t * a ^ 2)) *
      symHeat ρ L t X (fun i => X i + drift (WithLp.toLp 2 ![a,0]) t) := by
  rw [show tilted ρ L t a X = boosted ρ L t (WithLp.toLp 2 ![a,0]) X by
    refine tsum_congr fun g => ?_
    simp [projected, Fin.sum_univ_two]
    ring_nf, boosted_eq hρ L ht]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem tilted_le (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (a : ℝ) (X : Fin n → Plane) :
    tilted ρ L t a X ≤ ENNReal.ofReal (Real.exp (n * t * a ^ 2)) * symHeat ρ L t X X := by
  rw [tilted_eq hρ L ht]
  refine mul_le_mul_right ?_ _
  have h := symHeat_am hρ hL ht X (fun i => X i + drift (WithLp.toLp 2 ![a,0]) t)
  rw [symHeat_add hρ L ht, ← two_mul] at h
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h

end Disk
end BoseGas2D.Gas
