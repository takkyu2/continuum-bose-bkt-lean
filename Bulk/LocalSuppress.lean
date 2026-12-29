module

public import Bulk.LocalCounter
public import Bulk.LocalZero

/-! # Volume gain when occupied boxes are penalized -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal


open Removal

lemma discard {L u ρ T Z Y : ℝ} {n : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hTu : T ≤ u) (hρ : 0 < ρ)
    (hn : ρ * L^3 / 4 ≤ n) (hZ : 1 ≤ Real.exp (5 * (u / T * (ρ * L^3))) * Z)
    (hZ₀ : 0 ≤ Z)
    (hy : ENNReal.ofReal Y ≤
      ENNReal.ofReal (Real.exp (-(1/T * (256*u * (n - ρ * L^3 / 8))))) *
      ENNReal.ofReal (Real.exp (5 * (ρ * L^3)))) :
    Y ≤ Real.exp (-(16 * (u / T * (ρ * L^3)))) * Z := by
  have hu := hT.trans_le hTu
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hy
  refine (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hy |>.trans ?_
  rw [← mul_one (Real.exp _)]
  refine (mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ₀
  have h₁ := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ u/T)
  have h₂ := mul_le_mul_of_nonneg_right ((one_le_div hT).mpr hTu)
    (by positivity : 0 ≤ ρ*L^3)
  rw [show 1 / T * (256 * u * (n - ρ * L ^ 3 / 8)) =
    256 * (u / T) * (n - ρ * L ^ 3 / 8) by ring]
  linarith only [h₁,h₂,show 0 ≤ ρ*L^3 by positivity]

variable {L u ρ T b : ℝ} {n m k : ℕ} [NeZero k] {v : Space → ℝ≥0∞}

lemma suppression (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (hTu : T ≤ u)
    (hρ : 0 < ρ) (hn : ρ * L^3 / 4 ≤ n)
    (hcost : ∀ f : (Fin n → Space) → ℝ, IsTrial L (fun _ => Set.univ) f →
      (256*u) * (∫ X in cells (Fin n) L, charge L (ρ*(L/k)^3/8) b k X * f X ^ 2) ≤
        2⁻¹ * formEnergy L (energy v L m) f)
    (hi : boseRegion L n Set.univ 0 (1/T/2) ≤ ENNReal.ofReal (Real.exp (5 * (ρ*L^3))))
    (hZ : 1 ≤ Real.exp (5 * (u / T * (ρ * L^3))) * fieldTrace v L T m n 0) :
    boseTrace L n (fun X => energy v L m X - (-(256*u*b)) * count L (ρ*(L/k)^3/8) k X) (1/T) ≤
      Real.exp (-(16 * (u / T * (ρ * L^3)))) * boseTrace L n (energy v L m) (1/T) := by
  rw [Insertion.fieldTrace_zero] at hZ
  refine discard hL hT hTu hρ hn hZ (boseTrace_pos hL (isPotential_energy hv L m n)
    (by positivity)).le ?_
  have hc := counterterm hv hL (by positivity : 0 < 1/T) hcost
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  rw [show (k:ℝ)^3 * (ρ*(L/k)^3/8) = ρ*L^3/8 by field_simp] at hc
  exact hc.trans (mul_le_mul_right hi _)

end Bulk.Local
