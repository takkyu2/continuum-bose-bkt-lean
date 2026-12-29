module

public import Gas.Sector
public import Gas.Marker

/-! # Exact point probabilities of the total two-dimensional winding -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

/-- Probability of the two-component total winding w in the canonical ensemble. -/
def windProb (ρ L T : ℝ) (N : ℕ) (w : Fin 2 → ℤ) :=
  boseMean ρ L T N fun _ u => if ∑ i, u i = w then 1 else 0

namespace Disk

open Limit Cut BoseGas2D.Gas.Fourier

variable {ρ L T : ℝ} {n : ℕ}

theorem prob_eq (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (w : Fin 2 → ℤ) :
    windProb ρ L T n w =
    ((n ! : ℝ)⁻¹ * atom (wt ρ L (1/T) (n := n)) wind w) / (partitionFunction (disk ρ) L T n 0).re := by
  have hw := wt_summable hρ hL (one_div_pos.mpr hT) n
  have hs : Summable (fun g : Move n => if wind g = w then wt ρ L (1/T) g else 0) := by
    refine Summable.of_norm_bounded hw.norm fun g => ?_
    split <;> simp
  rw [windProb,boseMean,atom,sum_move hs]
  simp only [ite_mul,one_mul,zero_mul]
  rfl

theorem prob_pos (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (w : Fin 2 → ℤ) :
    0 ≤ windProb ρ L T n w := by
  rw [prob_eq hρ hL hT,atom]
  exact div_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun g =>
    ite_nonneg (wt_pos _ _ (one_div_pos.mpr hT) _) le_rfl)) (partition_pos hρ hL hT n).le

theorem winding_gaussian {ρ L T : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    {n : ℕ} (hn : 0 < n) (w : Fin 2 → ℤ) :
    0 ≤ windProb ρ L T n w ∧ windProb ρ L T n w ≤
      Real.exp (-(((w 0 : ℝ)^2 + (w 1 : ℝ)^2)*T*L^2/(4*n))) * windProb ρ L T n 0 := by
  refine ⟨prob_pos hρ hL hT n w,?_⟩
  rw [prob_eq hρ hL hT,prob_eq hρ hL hT,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _),
    ← mul_div_assoc,mul_left_comm]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (partition_pos hρ hL hT n).le
  rw [show (((w 0 : ℝ)^2 + (w 1 : ℝ)^2)*T*L^2/(4*n)) = radiusSq w / (4 * cm L (1/T) n) by
    unfold cm radiusSq; field_simp]
  exact gaussian_atom hρ hL (one_div_pos.mpr hT) hn w

def phi (ρ L T : ℝ) (n : ℕ) (z : ℝ × ℝ) :=
  (twistedZ ρ L T n (angle z) 1).re / (partitionFunction (disk ρ) L T n 0).re

theorem integrable_prob (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (w : Fin 2 → ℤ) :
    Integrable (fun z => phi ρ L T n z * Real.cos (mode w z)) square ∧
    (∫ z, phi ρ L T n z * Real.cos (mode w z) ∂square) = area * windProb ρ L T n w := by
  have ht := one_div_pos.mpr hT
  have hs := wt_summable hρ hL ht n
  have he (z : ℝ × ℝ) :
      phi ρ L T n z * Real.cos (mode w z) =
      ((n ! : ℝ)⁻¹ * signal (wt ρ L (1/T) (n := n)) wind w z) /
        (partitionFunction (disk ρ) L T n 0).re := by
    rw [phi, char_eq hρ hL hT, signal_eq hρ hL ht]
    ring
  simp_rw [he]
  refine ⟨((signal_int hs wind w).const_mul _).div_const _,?_⟩
  rw [integral_div,integral_const_mul,inverse hs,prob_eq hρ hL hT]
  ring

theorem integrable_phi (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    Integrable (phi ρ L T n) square ∧
    (∫ z, phi ρ L T n z ∂square) = area * windProb ρ L T n 0 := by
  simpa [mode] using integrable_prob hρ hL hT n 0

end Disk
end BoseGas2D.Gas
