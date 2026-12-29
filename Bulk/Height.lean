module

public import Bulk.LoopBoundsHeat
public import Bulk.TagTransfer

/-! # A common cutoff for the periodization of a bounded finite-range repulsion -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace Bulk

namespace Kernel
open LoopBounds

variable {v : Space → ℝ≥0∞} {L : ℝ}

theorem has_height (hv : IsRepulsive v) (hL : 0 < L) :
    ∃ m : ℕ, ∀ z, pairValue v L z ≤ (m:ℝ≥0∞) := by
  obtain ⟨R,hR,hr⟩ := hv.finite_range
  obtain ⟨A,hA,ha⟩ := hv.bounded
  let b := (4*Real.pi) ^ (-(3/2:ℝ)) * Real.exp (-R^2 / 4)
  have hb : 0 < b := by unfold b; positivity
  let c := ENNReal.ofReal (A/b)
  have he (x : Space) : v x ≤ c * ENNReal.ofReal (heat 1 x) := by
    by_cases hx : R < ‖x‖
    · rw [hr x hx]; exact zero_le
    have h : b ≤ heat 1 x := by
      simp only [b,heat,mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [norm_nonneg x]
    unfold c
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine (ha x).trans (ENNReal.ofReal_le_ofReal ?_)
    field_simp
    exact h
  have hf := ENNReal.mul_ne_top (show c ≠ ⊤ from ENNReal.ofReal_ne_top) (pheat_ne_top hL one_pos 0)
  obtain ⟨m,hm⟩ := exists_nat_gt (c * pheat L 1 0).toReal
  refine ⟨m, fun z => ?_⟩
  rw [pairValue_eq hv.even]
  refine le_trans (ENNReal.tsum_le_tsum fun i => he (z + period L i)) ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (pheat_le_zero hL one_pos z) c).trans ?_
  rw [← ENNReal.ofReal_toReal hf,← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hm.le

def cutoff (hv : IsRepulsive v) (hL : 0 < L) := (has_height hv hL).choose

theorem stable (hv : IsRepulsive v) (hL : 0 < L) {m n : ℕ} (hm : cutoff hv hL ≤ m) :
    energy (ι := Fin n) v L m = energy v L (cutoff hv hL) := by
  have h (z) : pairValue v L z ≤ (cutoff hv hL : ℝ≥0∞) := (has_height hv hL).choose_spec z
  have h' (z) : pairValue v L z ≤ (m:ℝ≥0∞) := (h z).trans (by exact_mod_cast hm)
  funext X
  simp only [energy,min_eq_left (h' _),min_eq_left (h _)]

end Kernel
end Bulk
