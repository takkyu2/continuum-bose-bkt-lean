module

public import Bulk.SheetFare
public import Bulk.SheetPrice

/-! # A single price suffices for the whole interval of allowed trial counts -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open Finset Classical Phase
open Bulk.RelayShift (coin price price_nn price_le price_meas hit_one flip_expansion
  near inside alpha alpha_pos localMass coin_nn coin_target window window_mass window_sub subset_floor)
open Bulk.Roll (Cost fan)
variable {m n : ℕ} {z : Plane} {w : Fin 2 → ℤ} {a G L D J H U r t : ℝ}

def toll (z : Plane) (w : Fin 2 → ℤ) (D J t : ℝ) :=
  price (pad z) (embed w) D J t / alpha^2

lemma calibrated (ha : 0 < a) (hG : 0 < G) (hL : 0 < L) (hl : (4*(2+G)/a)^2 ≤ L)
    (hr : r ≤ a*L/4) (hw : ∀ i, |(w i:ℝ)| ≤ r)
    (hm : 4 ≤ m) (hm' : a*L ≤ m) (hmL : (m:ℝ) ≤ L) (z : Plane) :
    Cost (pad z) (2*m) (toll z w (G*Real.sqrt L) (fare a G L r)) := by
  have h : 4*(2+G)/a ≤ Real.sqrt L :=
    (Real.le_sqrt (by positivity) hL.le).mpr hl
  rw [div_le_iff₀ ha] at h
  have hh := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg L)
  rw [mul_right_comm (Real.sqrt L),← sq,Real.sq_sqrt hL.le] at hh
  have hJ : 0 ≤ fare a G L r := by unfold fare;positivity
  have hα := alpha_pos
  refine ⟨price_meas.div_const _,fun t => div_nonneg (price_nn hJ _) (sq_nonneg _),
    ⟨(1+fare a G L r)/alpha^2,by positivity,
      fun t => div_le_div_of_nonneg_right (price_le hJ _) (sq_nonneg _)⟩,?_⟩
  intro t
  unfold toll
  rw [Bulk.Roll.fan_div,one_le_div (by positivity)]
  refine price_floor hm (U:=(2+G)*Real.sqrt L+r) ?_ ?_ hw hJ (sufficient hL ha hm' hmL) z t
  · linarith only [Real.sqrt_le_sqrt hmL, Real.sqrt_nonneg L]
  · linarith only [hh,hr,hm']

lemma point_of_fare {P : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : alpha^2/4 ≤ fare a G L r * P) :
    (alpha^2/36 * Real.exp (-(12*(2+G)^2/a))) *
      Real.exp (-(12/a*r^2/L)) / L ≤ P := by
  unfold fare at h
  rw [mul_pow,Real.sq_sqrt hL.le,
    show 12*((2+G)^2+r^2/L)/a = 12*(2+G)^2/a + 12/a*r^2/L by ring,Real.exp_add] at h
  rw [Real.exp_neg,Real.exp_neg]
  field_simp at h ⊢
  linarith

end BoseGas2D.Gas.Sheet
