module

public import Bulk.DenseScale
public import Bulk.ThermalMass

/-! # A change of units for a fixed, possibly anisotropic potential -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable {R b F : ℝ}

/-- A scale-independent fraction of the physical potential. -/
structure Portion (v : Space → ℝ≥0∞) (R ω : ℝ) : Prop where
  rep : IsRepulsive v
  pos : 0 < strength v
  radius : 0 < R
  reach : ∀ x, R < ‖x‖ → v x = 0
  fraction : 0 < ω
  small : ω ≤ 1
  height : ∀ x, ω * (v x).toReal ≤ (R^2)⁻¹
  mass : 8 * ω * strength v ≤ R * Spread.vol 1

lemma portion (hv : IsRepulsive v) (hi : 0 < strength v) : ∃ ω R : ℝ, Portion v R ω := by
  obtain ⟨R,hr,hR⟩ := hv.finite_range
  obtain ⟨F,hf,hF⟩ := hv.bounded
  have hb := Spread.vol_pos one_pos
  let ω := min 1 (min ((R^2)⁻¹/F) (R*Spread.vol 1/(8 * strength v)))
  have hw : 0 < ω := by unfold ω; positivity
  have ha : ω ≤ (R^2)⁻¹/F := (min_le_right _ _).trans (min_le_left _ _)
  have hc : ω ≤ R*Spread.vol 1/(8 * strength v) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ω,R,hv,hi,hr,hR,hw,min_le_left _ _, fun x => ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hf.le (hF x)) hw.le).trans
      ((le_div_iff₀ hf).mp ha)
  · linarith only [(le_div_iff₀ (by positivity)).mp hc]

lemma Portion.scaled_range (h : Portion v R ω) (hb : 0 < b)
    (x : Space) (hx : b*R < ‖x‖) : Normal.scaled v b x = 0 := by
  have hr : R < ‖b⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (lt_inv_mul_iff₀ hb).mpr hx
  rw [Normal.scaled,h.reach _ hr,mul_zero]

lemma Portion.seed (h : Portion v R ω) (hb : 0 < b) :
    Spread.Seed (fun x => ω * (Normal.scaled v b x).toReal)
      ((b*R)^2)⁻¹ (b*R) (ω / (1 / (b * strength v))) := by
  have hv := Normal.scaled_legal h.rep hb
  have hr := h.radius
  have hw := h.fraction
  refine ⟨measurable_const.mul hv.measurable.ennreal_toReal,fun x => by positivity,
    fun x => ?_,fun x hx => ?_,?_,?_⟩
  · rw [Normal.scaled,ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    calc
      _ = (b^2)⁻¹ * (ω * (v (b⁻¹ • x)).toReal) := by ring
      _ ≤ (b^2)⁻¹ * (R^2)⁻¹ := mul_le_mul_of_nonneg_left (h.height _) (by positivity)
      _ = _ := by rw [mul_pow,mul_inv]
  · rw [h.scaled_range hb x hx,ENNReal.toReal_zero,mul_zero]
  · rw [integral_const_mul,Normal.mass_eq hv,Normal.mass h.rep hb,div_div_eq_mul_div,div_one]
  · rw [Spread.vol_eq (by positivity),div_div_eq_mul_div,div_one]
    calc
      _ = b * (8 * ω * strength v) := by ring
      _ ≤ b * (R * Spread.vol 1) := mul_le_mul_of_nonneg_left h.mass hb.le
      _ = _ := by field_simp

end Bulk.Dense
