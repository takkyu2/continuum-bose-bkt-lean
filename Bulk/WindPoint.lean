module

public import Bulk.WindSector

/-! # Exact point probabilities of the total three-dimensional winding -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace Bulk

/-- Probability of the three-component total winding w in the canonical ensemble. -/
def windProb (v : Space → ℝ≥0∞) (L T : ℝ) (N : ℕ) (w : Fin 3 → ℤ) :=
  boseMean v L T N fun _ u => if ∑ i, u i = w then 1 else 0

namespace Winding

open Limit Cut Bulk.Vector Bulk.Cube

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

theorem prob_eq (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (w : Fin 3 → ℤ) :
    windProb v L T n w =
    ((n ! : ℝ)⁻¹ * atom (wt v L (1/T) (n := n)) wind w) / (partitionFunction v L T n 0).re := by
  have hw := wt_summable hv hL (one_div_pos.mpr hT) n
  have hs : Summable (fun g : Move n => if wind g = w then wt v L (1/T) g else 0) := by
    refine Summable.of_norm_bounded hw.norm fun g => ?_
    split <;> simp
  rw [windProb,boseMean,atom,sum_move hs]
  simp only [ite_mul,one_mul,zero_mul]
  rfl

theorem prob_pos (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (w : Fin 3 → ℤ) :
    0 ≤ windProb v L T n w := by
  rw [prob_eq hv hL hT,atom]
  exact div_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun g =>
    ite_nonneg (wt_pos hv _ (one_div_pos.mpr hT) _) le_rfl)) (Tag.partition_pos hv hL hT n).le

theorem winding_gaussian {v : Space → ℝ≥0∞} {L T : ℝ} (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {n : ℕ} (hn : 0 < n) (w : Fin 3 → ℤ) :
    0 ≤ windProb v L T n w ∧ windProb v L T n w ≤
      Real.exp (-(((w 0 : ℝ)^2 + (w 1 : ℝ)^2 + (w 2 : ℝ)^2)*T*L^2/(4*n))) * windProb v L T n 0 := by
  refine ⟨prob_pos hv hL hT n w,?_⟩
  rw [prob_eq hv hL hT,prob_eq hv hL hT,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _),
    ← mul_div_assoc,mul_left_comm]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Tag.partition_pos hv hL hT n).le
  rw [show (((w 0 : ℝ)^2 + (w 1 : ℝ)^2 + (w 2 : ℝ)^2)*T*L^2/(4*n)) = radiusSq w / (4 * cm L (1/T) n) by
    unfold cm radiusSq; field_simp]
  exact gaussian_atom hv hL (one_div_pos.mpr hT) hn w

def phi (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (z : (ℝ × ℝ) × ℝ) :=
  (twistedZ v L T n (angle z) 1).re / (partitionFunction v L T n 0).re

theorem integrable_prob (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (w : Fin 3 → ℤ) :
    Integrable (fun z => phi v L T n z * Real.cos (mode w z)) cube ∧
    (∫ z, phi v L T n z * Real.cos (mode w z) ∂cube) = area * windProb v L T n w := by
  have ht := one_div_pos.mpr hT
  have hs := wt_summable hv hL ht n
  have he (z : (ℝ × ℝ) × ℝ) :
      phi v L T n z * Real.cos (mode w z) =
      ((n ! : ℝ)⁻¹ * signal (wt v L (1/T) (n := n)) wind w z) /
        (partitionFunction v L T n 0).re := by
    rw [phi, char_eq hv hL hT, signal_eq hv hL ht]
    ring
  simp_rw [he]
  refine ⟨((signal_int hs wind w).const_mul _).div_const _,?_⟩
  rw [integral_div,integral_const_mul,inverse hs,prob_eq hv hL hT]
  ring

theorem integrable_phi (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    Integrable (phi v L T n) cube ∧
    (∫ z, phi v L T n z ∂cube) = area * windProb v L T n 0 := by
  simpa [mode] using integrable_prob hv hL hT n 0

end Winding
end Bulk
