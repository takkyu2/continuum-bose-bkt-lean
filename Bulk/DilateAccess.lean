module

public import Bulk.DilateWeight

/-! # Every nonzero repulsion supplies a temperature window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

lemma positive_volume (hv : IsRepulsive v) (hn : 0 < strength v) :
    0 < volume {x : Space | 0 < v x} := by
  by_contra! h
  have ha : v =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq,ae_iff]
    simpa only [Pi.zero_apply,← pos_iff_ne_zero] using le_antisymm h bot_le
  rw [strength,(lintegral_eq_zero_iff hv.measurable).mpr ha,ENNReal.toReal_zero] at hn
  exact lt_irrefl _ hn

lemma origin_after_change (hv : IsRepulsive v) (hn : 0 < strength v)
    (hb : 0 < b) {g Θ R : ℝ} (hg : 0 < g)
    (hr : ∀ x, R < ‖x‖ → v x = 0) (hR : b*R < Local.radius Θ) :
    Local.near (inner v b g) Θ := by
  have h : 0 < volume (b • {x : Space | 0 < v x}) := by
    rw [Measure.addHaar_smul_of_nonneg volume hb.le]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (positive_volume hv hn).ne')
  apply h.trans_le
  apply measure_mono
  rintro _ ⟨x,hx,rfl⟩
  change 0 < v x at hx
  have hx' : ‖x‖ ≤ R := le_of_not_gt fun e => hx.ne' (hr x e)
  refine ⟨?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_left hx' hb.le).trans_lt hR
  · rw [inner,inv_smul_smul₀ hb.ne']
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hx.ne')

theorem shape (hv : IsRepulsive v) (hn : 0 < strength v) (Θ : ℝ) :
    ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ →
      let W := inner v b g
      Measurable W ∧ (∀ z, W (-z) = W z) ∧ (∀ z, W z ≤ 1) ∧
        (∀ z, 1 < ‖z‖ → W z = 0) ∧ Local.near W Θ := by
  obtain ⟨A,hA,hmax⟩ := hv.bounded
  obtain ⟨R,hR,hr⟩ := hv.finite_range
  let b := min 1 (Local.radius Θ) / (2*R)
  have h := Local.radius_pos Θ
  have hb : 0 < b := by unfold b;positivity
  have hr' : b*R = min 1 (Local.radius Θ) / 2 := by unfold b;field_simp
  have h₁ : b*R ≤ 1 := by linarith [min_le_left 1 (Local.radius Θ)]
  have h₂ : b*R < Local.radius Θ := by linarith [min_le_right 1 (Local.radius Θ)]
  refine ⟨b,b^5/A,hb,by positivity,fun g hg hδ =>
    ⟨?_,?_,inner_bound hb hg hA hmax hδ,inner_support hb hr h₁ g,
      origin_after_change hv hn hb hg hr h₂⟩⟩
  · exact (hv.measurable.comp (measurable_const_smul _)).const_mul _
  · intro z
    rw [inner,inner,smul_neg,hv.even]

end Bulk.Dilate
