module

public import Bulk.WindPoint

/-! # Quantized Galilean boosts in three dimensions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Winding

open MeasureTheory Bulk.Vector Limit Cut Bulk.Cube
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

def raiseAll (n : ℕ) (u : Fin 3 → ℤ) : Equiv.Perm (Move n) where
  toFun g := ⟨g.perm, fun j => g.shift j + u⟩
  invFun g := ⟨g.perm, fun j => g.shift j - u⟩
  left_inv g := by simp
  right_inv g := by simp

lemma raise_wind (g : Move n) (u : Fin 3 → ℤ) :
    wind (raiseAll n u g) = wind g + n • u := by
  simp [wind,raiseAll,Finset.sum_add_distrib]

lemma raise_move (L : ℝ) (g : Move n) (u : Fin 3 → ℤ) (X : Fin n → Space) :
    move L (raiseAll n u g) X = fun i => move L g X i + period L u := by
  funext i
  simp [move,raiseAll,Unfold.period_add,add_assoc]

def tiltCost (L T : ℝ) (n : ℕ) (w u : Fin 3 → ℤ) :=
  Real.exp (-((radiusSq (w + n • u) - radiusSq w) * T * L^2 / (4*n)))

lemma gain_eq (hT : 0 < T) (hn : 0 < n) (L : ℝ)
    (g : Move n) (u : Fin 3 → ℤ) (X : Fin n → Space) :
    gain ((-(T/2)) • period L u) (1/T) X (move L g X) = tiltCost L T n (wind g) u := by
  rw [gain,shift_altitude,tiltCost,projected]
  simp only [← coord,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,PiLp.smul_apply,smul_eq_mul,
    Real.norm_eq_abs,sq_abs,Unfold.period_apply,radiusSq,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,
    Int.cast_add,Int.cast_mul,Int.cast_natCast]
  congr 1
  field_simp
  ring

lemma raise_wt (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hn : 0 < n)
    (g : Move n) (u : Fin 3 → ℤ) :
    wt v L (1/T) (raiseAll n u g) = tiltCost L T n (wind g) u * wt v L (1/T) g := by
  have ht := one_div_pos.mpr hT
  have hd : drift ((-(T/2)) • period L u) (1/T) = period L u := by
    rw [drift,smul_smul,show -2*(1/T)* -(T/2) = 1 by field_simp,one_smul]
  unfold wt wTrace shiftTrace
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun X => ?_)
  change planeKernel v L (1/T) X (move L (raiseAll n u g) X) =
    tiltCost L T n (wind g) u * planeKernel v L (1/T) X (move L g X)
  rw [raise_move,← gain_eq hT hn L g u X,← plane_drift hv hL ht,hd]

theorem boost_prob (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hn : 0 < n)
    (w u : Fin 3 → ℤ) :
    windProb v L T n (w+n • u) = tiltCost L T n w u * windProb v L T n w := by
  rw [prob_eq hv hL hT,prob_eq hv hL hT,← mul_div_assoc,mul_left_comm]
  congr 2
  unfold atom
  rw [← (raiseAll n u).tsum_eq,← tsum_mul_left]
  refine tsum_congr fun g => ?_
  simp only [raise_wind,add_left_inj,raise_wt hv hL hT hn,mul_ite,mul_zero]
  split_ifs with h
  · rw [h]
  rfl

end Bulk.Winding
