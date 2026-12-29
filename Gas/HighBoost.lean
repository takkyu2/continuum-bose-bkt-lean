module

public import Gas.WindPoint
public import BoseGas2D.Gas.UnfoldHeat

/-! # Galilean changes of lift at fixed particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Disk

open MeasureTheory Cut Limit
open scoped Nat
variable {ρ L T : ℝ} {n : ℕ}

def raiseAll (n : ℕ) (u : Fin 2 → ℤ) : Equiv.Perm (Move n) where
  toFun g := ⟨g.perm, fun j => g.shift j + u⟩
  invFun g := ⟨g.perm, fun j => g.shift j - u⟩
  left_inv g := by simp
  right_inv g := by simp

lemma raise_wind (g : Move n) (u : Fin 2 → ℤ) :
    wind (raiseAll n u g) = wind g + n • u := by
  simp [wind,raiseAll,Finset.sum_add_distrib]

lemma raise_move (L : ℝ) (g : Move n) (u : Fin 2 → ℤ) (X : Fin n → Plane) :
    move L (raiseAll n u g) X = fun i => move L g X i + period L u := by
  funext i
  simp [move,raiseAll,Unfold.period_add,add_assoc]

def tiltCost (L T : ℝ) (n : ℕ) (w u : Fin 2 → ℤ) :=
  Real.exp (-((radiusSq (w + n • u) - radiusSq w) * T * L^2 / (4*n)))

lemma gain_eq (hT : 0 < T) (hn : 0 < n) (L : ℝ)
    (g : Move n) (u : Fin 2 → ℤ) (X : Fin n → Plane) :
    gain ((-(T/2)) • period L u) (1/T) X (move L g X) = tiltCost L T n (wind g) u := by
  rw [gain,shift_level,tiltCost,projected]
  simp only [← coord,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,PiLp.smul_apply,smul_eq_mul,
    Real.norm_eq_abs,sq_abs,Unfold.period_apply,radiusSq,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,
    Int.cast_add,Int.cast_mul,Int.cast_natCast]
  congr 1
  field_simp
  ring

lemma raise_wt (hρ : 1 ≤ ρ) (hT : 0 < T) (hn : 0 < n) (L : ℝ)
    (g : Move n) (u : Fin 2 → ℤ) :
    wt ρ L (1/T) (raiseAll n u g) = tiltCost L T n (wind g) u * wt ρ L (1/T) g := by
  have ht := one_div_pos.mpr hT
  have hd : drift ((-(T/2)) • period L u) (1/T) = period L u := by
    rw [drift,smul_smul,show -2*(1/T)* -(T/2) = 1 by field_simp,one_smul]
  unfold wt wTrace shiftTrace
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun X => ?_)
  change planeKernel (disk ρ) L (1/T) X (move L (raiseAll n u g) X) =
    tiltCost L T n (wind g) u * planeKernel (disk ρ) L (1/T) X (move L g X)
  rw [raise_move,← gain_eq hT hn L g u X,← plane_drift hρ L ht,hd]

theorem boost_prob (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (hn : 0 < n)
    (w u : Fin 2 → ℤ) :
    windProb ρ L T n (w+n • u) = tiltCost L T n w u * windProb ρ L T n w := by
  rw [prob_eq hρ hL hT,prob_eq hρ hL hT,← mul_div_assoc,mul_left_comm]
  congr 2
  unfold Fourier.atom
  rw [← (raiseAll n u).tsum_eq,← tsum_mul_left]
  refine tsum_congr fun g => ?_
  simp only [raise_wind,add_left_inj,raise_wt hρ hT hn,mul_ite,mul_zero]
  split_ifs with h
  · rw [h]
  rfl

end BoseGas2D.Gas.Disk
