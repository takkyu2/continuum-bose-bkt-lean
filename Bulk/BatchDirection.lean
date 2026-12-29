module

public import Bulk.LocalRequirement
public import Bulk.BatchAngular
public import Bulk.BatchScale
public import Bulk.TwistPass
public import Bulk.ColdClip
public import Bulk.GapCut
public import Bulk.GapModel

/-! # Uniform discount at a finite angle after the grid limits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable [ThermalWindow] {C ω : ℝ}


theorem cold_direction {V : ℝ} (hC : 0 < C) (hw : 0 < ω) (hV : 0 < V) :
    ∃ D ξ : ℝ, 0 < D ∧ 0 < ξ ∧ ∀ S : ℝ, 0 < S → ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ b : ℕ, 1 ≤ b → ∀ ρ T : ℝ, 0 < ρ →
      (b:ℝ)/ρ < ξ → IsLow ρ T → ∀ v, Gap.Narrow v ρ C ω →
      (∀ x, v x ≤ ENNReal.ofReal (V*ρ^2)) →
        ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → ρ * L^3 / 2 ≤ n + 1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
        ∀ (z : Space) (a : Fin 3), |z a| ≤ 1/2 →
          (twistedZ v L T (n+1) z (2*Real.pi)).re ≤
            Real.exp (-(min (S*L) ((b:ℝ)*L/(3*D)/T * (z a)^2 / 16))) *
              (partitionFunction v L T (n+1) 0).re := by
  let _ : Regime := narrow hw
  obtain ⟨M,p,q,hM,hp,hp1,hq,hmask⟩ := mask_uniform
  obtain ⟨D,ξ,A,a,hD,hξ,hA,ha,h⟩ := Gap.batch_cut hM hp hp1 hq one_pos hC hV
  have ht : Filter.Tendsto (fun ρ : ℝ => A * Real.exp (-(a*ρ))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop ha)).const_mul A
  obtain ⟨d,hd⟩ := Filter.eventually_atTop.mp (ht.eventually_le_const (show 0 < q/4 by positivity))
  refine ⟨D,min ξ (1/(|d|+1)),hD,by positivity,fun S hS => ?_⟩
  obtain ⟨R,hR⟩ := exists_nat_gt (3*D*S)
  obtain ⟨k₀,hk₀⟩ := hmask 1 one_pos R
  obtain ⟨L₀,hL₀,hL⟩ := h (max 2 k₀)
  refine ⟨L₀,hL₀,fun b hb ρ T hρ hbρ hT v hnarrow hv => ?_⟩
  obtain ⟨hbρ,hbr⟩ := lt_min_iff.mp hbρ
  have h1 : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  rw [div_lt_div_iff₀ hρ (by positivity)] at hbr
  have henv := hd ρ (by nlinarith [le_abs_self d,abs_nonneg d])
  obtain ⟨m₀,hm₀⟩ := hnarrow.kernels
  have hL := hL b hb ρ T hρ hbρ hT henv
  intro L n hl hn hn' z a hz
  refine pass_from m₀ hnarrow.rep.measurable (hL₀.trans_le hl) hT.1 z
    (by positivity) (fun m hm => ?_)
  obtain ⟨p₀,hp₀⟩ := hL L m n hl (narrowGas hw (hm₀ m hm)) hnarrow.range hv hn hn'
  refine ⟨p₀,fun P hP => ?_⟩
  obtain ⟨k,inst,s,t,j',J,r₀,ν,q₁,K₁,M₁,rfl,hk,hs,hsD,ht,hβ,_,_,htJ,_,hj,w,hw,hrare⟩ :=
    hp₀ P hP
  rw [mul_one] at hβ
  obtain ⟨hk2,hkk⟩ := max_le_iff.mp hk
  refine (repeated_grid hnarrow.rep hs hT.1 hj ht htJ (by unfold tail; positivity)
    (tail_le one_pos R k) hp.le (hk₀ b k hkk) hw hrare z a hz).trans ?_
  refine add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have h₁ : (k : ℝ) ≤ 3*((k/2:ℕ):ℝ) := by exact_mod_cast (show k ≤ 3*(k/2) by omega)
  have h₂ : (k : ℝ)*s ≤ 3*((k/2:ℕ):ℝ)*D :=
    mul_le_mul h₁ hsD (by linarith) (by positivity)
  have ht0 := hT.1
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  refine clipped (b:=b*(k/2)) hT.1 hβ
    (show |pole z a 0| ≤ 1/2 by simpa using hz) (by unfold tail;positivity) ?_ ?_ ?_
  · unfold tail
    rw [mul_div_cancel₀ _ two_ne_zero,div_one,Real.exp_le_exp,neg_le_neg_iff,Nat.cast_mul]
    refine (min_le_left _ _).trans ?_
    calc
      _ ≤ S * (3*((k/2:ℕ):ℝ)*D) := mul_le_mul_of_nonneg_left h₂ hS.le
      _ = 3*D*S*((k/2:ℕ):ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hR.le (by positivity)
  · positivity
  simp only [component]
  refine (min_le_right _ _).trans ?_
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ hT.1.le) (sq_nonneg _)) (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b : (0:ℝ) ≤ b)]

theorem batch_direction {V : ℝ} (hC : 0 < C) (hw : 0 < ω) (hV : 0 < V) :
    ∃ D ξ : ℝ, 0 < D ∧ 0 < ξ ∧ ∀ b : ℕ, 1 ≤ b → ∀ ρ T : ℝ, 0 < ρ →
      (b:ℝ)/ρ < ξ → IsLow ρ T → ∀ v, Gap.Narrow v ρ C ω →
      (∀ x, v x ≤ ENNReal.ofReal (V*ρ^2)) → ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → ρ * L^3 / 2 ≤ n + 1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
        ∀ (z : Space) (a : Fin 3), |z a| ≤ 1/2 →
          (twistedZ v L T (n+1) z (2*Real.pi)).re ≤
            Real.exp (-(b:ℝ)*L/(3*D)/T * (z a)^2 / 16) *
              (partitionFunction v L T (n+1) 0).re := by
  obtain ⟨D,ξ,hD,hξ,h⟩ := cold_direction hC hw hV
  refine ⟨D,ξ,hD,hξ,fun b hb ρ T hρ hbρ ht v hv hheight => ?_⟩
  have hT := ht.1
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  obtain ⟨L₀,hL₀,hi⟩ := h ((b:ℝ)/(3*D)/T) (by positivity)
  refine ⟨L₀,hL₀,fun L n hl hn hn' z a hz => ?_⟩
  have hL := hL₀.trans_le hl
  have hi' := hi b hb ρ T hρ hbρ ht v hv hheight L n hl hn hn' z a hz
  have hl' : ((b:ℝ)*L/(3*D)/T * (z a)^2 / 16) ≤ (b:ℝ)/(3*D)/T * L := by
    have hsq : (z a)^2 ≤ 16 := by nlinarith [sq_abs (z a),abs_nonneg (z a)]
    calc _ ≤ ((b:ℝ)*L/(3*D)/T * 16 / 16) := by gcongr
      _ = _ := by ring
  rw [min_eq_right hl'] at hi'
  simpa only [neg_mul,neg_div] using hi'

end Bulk.Vector
