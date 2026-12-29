module

public import Gas.Pass
public import Gas.AngularCut
public import BoseGas2D.Gas.GridLower

/-! # Uniform suppression on the principal interval -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Phase

lemma loss_cap {T x δ : ℝ} {b t : ℕ} {z : Plane} (hT : 0 < T) (ht : 1/T ≤ (t:ℝ))
    (hz : |z 0| ≤ 1/2) (hd : 0 ≤ δ) (he : 2*δ ≤ Real.exp (-x))
    (hx : 0 ≤ x) (hl : x ≤ (b:ℝ)/T * (z 0)^2 / 16) :
    δ + (1-δ) * (rate z^b)^t ≤ Real.exp (-x) := by
  have h : rate z ≤ Real.exp (-(z 0)^2 / 8) := by
    unfold rate
    rw [sq_abs]
    linarith [Real.add_one_le_exp (-(z 0)^2 / 8)]
  have hp : (rate z^b)^t ≤ Real.exp (-x)^2 := by
    refine (pow_le_pow_left₀ (pow_nonneg (rate_bounds hz).1 b)
      (pow_le_pow_left₀ (rate_bounds hz).1 h b) t).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    have h' := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (b:ℝ)*(z 0)^2)
    rw [div_eq_mul_one_div (b : ℝ)] at hl
    linarith only [hl,h']
  let y := Real.exp (-x)
  have hy : y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hy0 : 0 < y := Real.exp_pos _
  change 2*δ ≤ y at he
  have hid : 0 ≤ (1-y)*(y-δ*(1+y)) :=
    mul_nonneg (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hy hd])
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1-δ))).trans
    (show δ+(1-δ)*y^2 ≤ y by linarith)

variable {T : ℝ} {t : ℕ}

theorem suppress (b : ℕ) (hT : 0 < T) (ht : 1/T ≤ (t:ℝ)) {z : Plane} (hz : |z 0| ≤ 1/2) :
    let δ := Real.exp (-(b:ℝ)/T) / 2
    δ + (1-δ) * (rate z^b)^t ≤ Real.exp (-(b:ℝ)/T * (z 0)^2 / 16) := by
  let x := (b:ℝ)/T * (z 0)^2 / 16
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ (b:ℝ)/T := by
    have ha : (z 0)^2 ≤ 16 := by nlinarith [sq_abs (z 0),abs_nonneg (z 0)]
    unfold x
    linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (b:ℝ)/T)]
  refine loss_cap hT ht hz (by positivity : 0 ≤ Real.exp (-(b:ℝ)/T) / 2)
    (x:=x) ?_ hx le_rfl |>.trans_eq ?_
  · rw [mul_div_cancel₀ _ two_ne_zero,Real.exp_le_exp,neg_div,neg_le_neg_iff]
    exact hx1
  · unfold x
    ring_nf

variable [ThermalWindow]

theorem one_direction :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ b : ℕ, 1 ≤ b → ∀ ρ T : ℝ, 0 < ρ →
      (b:ℝ) / ρ < ξ → IsLow ρ T → ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n+1:ℝ) ≤ 2*ρ*L^2 →
        ∀ z : Plane, |z 0| ≤ 1/2 →
          (twistedZ ρ L T (n+1) z (2*Real.pi)).re ≤ Real.exp (-(b:ℝ)/T * (z 0)^2 / 16) *
            (partitionFunction (disk ρ) L T (n+1) 0).re := by
  obtain ⟨M,p,q,hM,hp,hp1,hq,hmask⟩ := mask_bound
  obtain ⟨D,ξ,_,hξ,h⟩ := exists_cut hM hp hp1 hq (by norm_num : (0:ℝ)<1)
  refine ⟨ξ,hξ,fun b hb ρ T hρ hbρ hT => ?_⟩
  let δ := Real.exp (-(b:ℝ)/T) / 2
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := by
    have ht := hT.1
    have he : Real.exp (-(b:ℝ)/T) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by simp) ht.le)
    unfold δ; linarith
  obtain ⟨k₀,hk₀⟩ := hmask δ hd hd1
  obtain ⟨L₀,hL₀,hL⟩ := h b hb ρ T hρ hbρ hT k₀
  refine ⟨L₀,hL₀,fun L n hl hn hn' z hz => pass (hL₀.trans_le hl) hT.1 z (by positivity)
    (fun m hm => ?_)⟩
  obtain ⟨p₀,hp₀⟩ := hL L m n hl hm hn hn'
  refine ⟨p₀,fun P hP => ?_⟩
  obtain ⟨k,inst,s,t,j',J,r₀,ν,q₁,K₁,M₁,rfl,hk,hs,_,ht,hβ,_,_,htJ,_,hj,w,hw,hrare⟩ :=
    hp₀ P hP
  rw [mul_one] at hβ
  refine (grid (Disk.repulsive hρ) hs hT.1 hj ht htJ hd.le hd1 hp.le
    (hk₀ k hk) hw hrare z hz).trans ?_
  exact add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal (suppress b hT.1 hβ hz)) _)

end BoseGas2D.Gas.Phase
