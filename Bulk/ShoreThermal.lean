module

public import Bulk.ShoreBound

/-! # Converting the chemical cap and tilted sum to physical units -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset
open scoped ENNReal Nat
variable {Y : ℕ → ℝ → ℝ≥0∞} {Z : ℕ → ℝ≥0∞} {P : ℕ → ℝ}
  {a b t q L r x D ε C T : ℝ} {B n k i m j : ℕ} {v : Space → ℝ≥0∞}
open Filter Topology Limit
open BoseGas2D.Gas (links pairSum)
variable {f : Space → ℝ}

lemma activity (hv : IsRepulsive v) (hi : 0 < strength v)
    (hD : 0 < D) (hT : 0 < T) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, ((j+1:ℕ):ℝ) ≤ D*L^3 →
      den v L T j / den v L T (j+1) ≤ Real.exp (3*(D*strength v/T)) := by
  obtain ⟨z,hz,h1,_,hu⟩ := Bath.chemical hv hD hT
  obtain ⟨L₀,_,hl⟩ := hu _ (mul_pos hD hi)
  filter_upwards [eventually_ge_atTop L₀] with L hL
  intro j hj
  obtain ⟨hp,hp',hh⟩ := hl L j hL hj
  have hd : 0 < den v L T j / den v L T (j+1) := div_pos hp hp'
  rw [← Real.log_le_log_iff hd (Real.exp_pos _),Real.log_exp,← mul_le_mul_iff_right₀ hT]
  rw [show T*(3*(D*strength v/T)) = 3*D*strength v by field_simp]
  refine hh.trans ?_
  have hlog := mul_nonpos_of_nonneg_of_nonpos hT.le (Real.log_nonpos hz.le h1)
  linarith

lemma finite_price (f : Space → ℝ) (x y : ℝ)
    (h : ∑ i ∈ range B, Fugacity.torus (Real.sqrt T*L) (i+1) * Real.exp (x*((i+1:ℕ):ℝ)) ≤ y) :
    ∑ i ∈ range B, price L T f i * Real.exp (x*((i+1:ℕ):ℝ)) ≤
      vol L f * (Real.sqrt T)^3 * y := by
  simp only [price,mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (vol_nn _ _)

lemma admissible (he : 0 < ε) (hC : 0 ≤ C) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : Space → ℝ≥0∞) (D T : ℝ) (B : ℕ), 0 < D → 0 < T →
      critical * (Real.sqrt T)^3 ≤ D → D * strength v ^3 ≤ δ →
      4 * (3+r) * (D*strength v/T) * B ≤ C + Real.log B →
      ∀ᶠ L : ℝ in atTop, ∀ f : Space → ℝ,
        (∑ i ∈ range B, price L T f i *
          Real.exp ((3*(D*strength v/T)+r*(D*strength v/T))*((i+1:ℕ):ℝ))) ≤
        vol L f * (critical * (Real.sqrt T)^3 + ε*D) := by
  obtain ⟨δ,hδ,h⟩ := Clip.small_tilt hC he (show 0 < 3+r by positivity)
  refine ⟨δ,hδ, fun v D T B hD hT hd hi hB => ?_⟩
  let b := Real.sqrt T
  have hb : 0 < b := Real.sqrt_pos.mpr hT
  have hb2 : b^2 = T := Real.sq_sqrt hT.le
  have hs := strength_nn v
  have h1 : critical ≤ D / b^3 := (le_div_iff₀ (by positivity)).mpr hd
  have h2 : D/b^3 * (b*strength v)^3 ≤ δ := by
    rwa [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have hc := h _ _ h1 (mul_nonneg hb.le hs) h2
  rw [show (3+r)*(D/b^3)*(b*strength v) = (3+r)*(D*strength v/T) by rw [← hb2];field_simp] at hc
  have hm : Clip.Fits C ((3+r)*(D*strength v/T)) B := by unfold Clip.Fits; linarith
  have hl := (tendsto_id.atTop_mul_const hb : Tendsto (fun L : ℝ => L*b) atTop atTop)
  filter_upwards [hl.eventually (Clip.tilt_box hC hm hc)] with L hu
  intro f
  rw [mul_comm L b] at hu
  rw [← add_mul]
  refine (finite_price f _ _ hu.le).trans_eq ?_
  change vol L f * b^3 * (critical + ε * (D/b^3)) = vol L f * (critical*b^3 + ε*D)
  field_simp
  <;> ring

end Bulk.Shore
