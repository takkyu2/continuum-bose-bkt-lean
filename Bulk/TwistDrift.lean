module

public import Bulk.Reduced
public import Bulk.TwistModel
import Bulk.ArmsCutShift
import Bulk.GalerkinKernel

/-! # Common drift of all particles in the exact Dyson series -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Bulk.Vector

open Cut Kernel

variable {V : Space → ℝ≥0∞} {L t : ℝ} {n : ℕ}

def drift (a : Space) (t : ℝ) : Space := (-2 * t) • a

def altitude (a : Space) (X : Fin n → Space) : ℝ := ∑ k, a k * ∑ i, X i k

def gain (a : Space) (t : ℝ) (X Y : Fin n → Space) : ℝ :=
  Real.exp (altitude a Y - altitude a X - n * t * ‖a‖ ^ 2)

theorem drift_combo (a : Space) (t s : ℝ) : drift a (t - s) + drift a s = drift a t := by
  rw [drift, drift, drift, ← add_smul]
  ring_nf

theorem heat_drift (a : Space) (t : ℝ) (z : Space) :
    heat t (z + drift a t) =
      Real.exp ((∑ k, a k * z k) - t * ‖a‖ ^ 2) * heat t z := by
  by_cases ht : t = 0
  · simp [ht, heat]
  rw [heat, heat, mul_left_comm, ← Real.exp_add]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, drift, Real.norm_eq_abs, sq_abs,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  congr 2
  field_simp
  ring

theorem free_drift (a : Space) (t : ℝ) (X Y : Fin n → Space) :
    freeKernel t X (fun i => Y i + drift a t) = gain a t X Y * freeKernel t X Y := by
  have h : ∀ i, Y i + drift a t - X i = Y i - X i + drift a t := fun i => by abel
  simp_rw [freeKernel, h, heat_drift, Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, gain, altitude, altitude,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [PiLp.sub_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  ring_nf

theorem dyson_add (L : ℝ) (V : Space → ℝ≥0∞) (m : ℕ) (k : ℕ) (t : ℝ) (X Y : Fin n → Space) (z : Space) :
    dyson (energy V L m) k t (fun i => X i + z) (fun i => Y i + z) =
      dyson (energy V L m) k t X Y :=
  Galerkin.dyson_equiv (MeasurableEquiv.addRight (fun _ => z))
    (measurePreserving_add_right volume (fun _ => z))
    (fun s X Y => ArmsCut.freeKernel_translate s X Y z)
    (fun X => ArmsCut.energy_translate V L m X z) k t X Y

theorem dyson_drift (L : ℝ) (V : Space → ℝ≥0∞) (m : ℕ) (a : Space) (k : ℕ) (t : ℝ) (X Y : Fin n → Space) :
    dyson (energy V L m) k t X (fun i => Y i + drift a t) =
      gain a t X Y * dyson (energy V L m) k t X Y := by
  induction k generalizing t X Y with
  | zero => exact free_drift a t X Y
  | succ k ih =>
    rw [dyson, dyson, mul_neg, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← integral_add_right_eq_self _ (fun _ => drift a s : Fin n → Space),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun Q => ?_)
    have hd : dyson (energy V L m) k (t - s) (fun i => Q i + drift a s)
        (fun i => Y i + drift a t) =
        gain a (t - s) Q Y * dyson (energy V L m) k (t - s) Q Y := by
      rw [← ih]
      have he := dyson_add L V m k (t - s) Q (fun i => Y i + drift a (t - s)) (drift a s)
      simpa only [add_assoc, drift_combo] using he
    have hg : gain a s X Q * gain a (t - s) Q Y = gain a t X Y := by
      rw [gain, gain, gain, ← Real.exp_add]
      congr 1
      ring
    dsimp only
    rw [show Q + (fun _ => drift a s : Fin n → Space) = fun i => Q i + drift a s from rfl,
      free_drift, ArmsCut.energy_translate, hd, ← hg]
    ring

theorem plane_drift (hV : IsRepulsive V) (hL : 0 < L) (ht : 0 < t) (a : Space) (X Y : Fin n → Space) :
    planeKernel V L t X (fun i => Y i + drift a t) =
      gain a t X Y * planeKernel V L t X Y := by
  rw [plane_eq hV hL ht, plane_eq hV hL ht, boundedKernel, boundedKernel, ← tsum_mul_left]
  exact tsum_congr fun k => dyson_drift L V (cutoff hV hL) a k t X Y

theorem shift_altitude (a : Space) (L : ℝ) (X : Fin n → Space) (g : Move n) :
    altitude a (move L g X) - altitude a X = L * projected a g.shift := by
  rw [altitude, altitude, ← Finset.sum_sub_distrib, projected, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [move, PiLp.add_apply, Unfold.period_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Equiv.sum_comp g.perm fun i => X i k]
  ring

def boosted (V : Space → ℝ≥0∞) (L t : ℝ) (a : Space) (X : Fin n → Space) : ℝ≥0∞ :=
  ∑' g : Move n, lifted V L t X (move L g X) *
    ENNReal.ofReal (Real.exp (L * projected a g.shift))

theorem boosted_eq (hV : IsRepulsive V) (hL : 0 < L) (ht : 0 < t) (a : Space) (X : Fin n → Space) :
    boosted V L t a X = ENNReal.ofReal (Real.exp (n * t * ‖a‖ ^ 2)) *
      symHeat V L t X (fun i => X i + drift a t) := by
  rw [boosted, symHeat, Block.mass, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun g => ?_
  rw [move_add, lifted, lifted, plane_drift hV hL ht, gain, shift_altitude,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, mul_comm]
  congr 3
  ring


end Bulk.Vector
