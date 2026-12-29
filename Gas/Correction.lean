module

public import Gas.FullRatio

/-! # An explicit normal interval including the first logarithmic correction -/

@[expose] public section
noncomputable section
namespace BoseGas2D.Gas.Disk

def effectiveLog (u : ℝ) :=
  u - Real.log (u/4) + (Real.log (u/4)-2)/(u+1)

lemma denominator {u : ℝ} (hu : 32 ≤ u) :
    0 < effectiveLog u ∧ u - Real.log u + Real.log 4 ≤ effectiveLog u ∧
    effectiveLog u + 4/(Real.pi * effectiveLog u) < u + Real.log 4 - Real.log (effectiveLog u) := by
  have hu0 : 0 < u := by linarith
  have h8 : (8:ℝ) ≤ u/4 := by linarith
  have hlog : 2 ≤ Real.log (u/4) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) h8)
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
  have he : u - Real.log (u/4) ≤ effectiveLog u :=
    le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))
  have hbig : 3*u/4 ≤ effectiveLog u := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < u/4)]
  have hv : 0 < effectiveLog u := by linarith
  refine ⟨hv,?_,?_⟩
  · rw [Real.log_div hu0.ne' (by norm_num)] at he
    linarith
  have hcost : 4 / (Real.pi * effectiveLog u) < 2 / u := by
    rw [div_lt_div_iff₀ (by positivity) hu0]
    nlinarith [Real.pi_gt_three]
  have hstep : effectiveLog u + 2/u + (effectiveLog u/u - 1) = u - Real.log (u/4) := by
    unfold effectiveLog
    field_simp
    ring
  have h := Real.log_le_sub_one_of_pos (div_pos hv hu0)
  rw [Real.log_div hv.ne' hu0.ne'] at h
  rw [Real.log_div hu0.ne' (by norm_num)] at hstep
  linarith

lemma renewal_temperature_cutoff {ρ : ℝ} (hρ : Real.exp 32 ≤ ρ) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 4*Real.pi*ρ/(Real.log ρ - Real.log (Real.log ρ) + Real.log 4) ∧
      4*Real.pi*ρ/H < Real.log (H/Real.pi) - H/(Real.pi^2*ρ) := by
  have hρ0 := (Real.exp_pos _).trans_le hρ
  have hu := (Real.le_log_iff_exp_le hρ0).mpr hρ
  have hu0 : 0 < Real.log ρ := by linarith
  obtain ⟨hD,hc,hs⟩ := denominator hu
  have hd : 0 < Real.log ρ - Real.log (Real.log ρ) + Real.log 4 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log ρ/4)
    rw [Real.log_div hu0.ne' (by norm_num)] at h
    linarith
  let D := effectiveLog (Real.log ρ)
  let H := 4*Real.pi*ρ/D
  have hH : 0 < H := by unfold H D; positivity
  have hs' : 4*Real.pi*ρ/H < Real.log (H/Real.pi) - H/(Real.pi^2*ρ) := by
    have hD' : 0 < D := hD
    rw [show H/Real.pi = ρ*4/D by unfold H; field_simp,
      show 4*Real.pi*ρ/H = D by unfold H; field_simp,
      show H/(Real.pi^2*ρ) = 4/(Real.pi*D) by unfold H; field_simp,
      Real.log_div (by positivity) hD'.ne',Real.log_mul hρ0.ne' (by norm_num)]
    exact lt_sub_iff_add_lt.mpr hs
  exact ⟨H,hH,div_le_div_of_nonneg_left (by positivity) hd hc,hs'⟩

theorem corrected_normal {ρ : ℝ} (hρ : Real.exp 32 ≤ ρ) :
    (∀ T, 4*Real.pi*ρ/(Real.log ρ - Real.log (Real.log ρ) + Real.log 4) ≤ T →
      IsNormalPhase (disk ρ) ρ T) ∧
    upperEndpoint (disk ρ) ρ ≤
      ((4*Real.pi*ρ/(Real.log ρ - Real.log (Real.log ρ) + Real.log 4) : ℝ) : EReal) := by
  have hρ0 := (Real.exp_pos _).trans_le hρ
  obtain ⟨H,hH,hHT,hs⟩ := renewal_temperature_cutoff hρ
  have ht (T : ℝ) (hT : H ≤ T) := full_normal hρ0 hH hT hs
  exact ⟨fun T h => ht T (hHT.trans h),sInf_le ⟨_,rfl,hH.trans_le hHT,
    fun T hT => ht T (hHT.trans hT.le)⟩⟩

end BoseGas2D.Gas.Disk
