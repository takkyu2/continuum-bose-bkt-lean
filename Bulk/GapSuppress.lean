module

public import Bulk.LocalRequirement
public import Bulk.TwistAngular
public import Bulk.TwistPass
public import Gas.Suppress
public import Bulk.GapCut
public import Bulk.GapModel

/-! # Discount at a finite angle after the grid limits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable [ThermalWindow] {C ω : ℝ}

open BoseGas2D.Gas.Phase (suppress)

theorem narrow_direction (hC : 0 < C) (hw : 0 < ω) :
    ∃ D ξ : ℝ, 0 < D ∧ 0 < ξ ∧ ∀ ρ T : ℝ, 0 < ρ →
      1/ρ < ξ → IsLow ρ T → ∀ v, Gap.Narrow v ρ C ω → ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → ρ * L^3 / 2 ≤ n + 1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
        ∀ (z : Space) (a : Fin 3), |z a| ≤ 1/2 →
          (twistedZ v L T (n+1) z (2*Real.pi)).re ≤
            Real.exp (-((1:ℕ):ℝ)*L/(3*D)/T * (z a)^2 / 16) *
              (partitionFunction v L T (n+1) 0).re := by
  letI : Regime := narrow hw
  obtain ⟨M,p,q,hM,hp,hp1,hq,hmask⟩ := mask_bound
  obtain ⟨D,ξ,hD,hξ,h⟩ := Gap.cut hM hp hp1 hq one_pos hC
  refine ⟨D,ξ,hD,hξ,fun ρ T hρ hbρ hT v hnarrow => ?_⟩
  let b : ℕ := 1
  obtain ⟨m₀,hm₀⟩ := hnarrow.kernels
  obtain ⟨k₀,hk₀⟩ := hmask T hT.1 b
  obtain ⟨L₀,hL₀,hL⟩ := h (max 2 k₀)
  have hL := hL ρ T hρ hbρ hT
  refine ⟨L₀,hL₀,fun L n hl hn hn' z a hz => pass_from m₀ hnarrow.rep.measurable (hL₀.trans_le hl) hT.1 z
    (by positivity) (fun m hm => ?_)⟩
  obtain ⟨p₀,hp₀⟩ := hL L m n hl (narrowGas hw (hm₀ m hm)) hnarrow.range hn hn'
  refine ⟨p₀,fun P hP => ?_⟩
  obtain ⟨k,inst,s,t,j',J,r₀,ν,q₁,K₁,M₁,rfl,hk,hs,hsD,ht,hβ,_,_,htJ,_,hj,w,hw,hrare⟩ :=
    hp₀ P hP
  rw [mul_one] at hβ
  obtain ⟨hk2,hkk⟩ := max_le_iff.mp hk
  refine (grid hnarrow.rep hs hT.1 hj ht htJ (by unfold tail; positivity)
    (tail_le hT.1 b k) hp.le (hk₀ k hkk) hw hrare z a hz).trans ?_
  refine add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have hi := suppress (b*(k/2)) hT.1 hβ (show |pole z a 0| ≤ 1/2 by simpa using hz)
  simp only [component] at hi
  refine hi.trans (Real.exp_le_exp.mpr ?_)
  have h₁ : (k : ℝ) ≤ 3*((k/2:ℕ):ℝ) := by exact_mod_cast (show k ≤ 3*(k/2) by omega)
  have h₂ : (k : ℝ)*s ≤ 3*((k/2:ℕ):ℝ)*D :=
    mul_le_mul h₁ hsD (by linarith) (by positivity)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ hT.1.le) (sq_nonneg _)) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  push_cast
  norm_num [b]
  linarith only [h₂]

end Bulk.Vector
