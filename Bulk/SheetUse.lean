module

public import Bulk.SheetLimit
public import Bulk.SheetGrid
public import BoseGas2D.Gas.GridLower

/-! # Spend a fixed fraction of the planar coin and time budget -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Phase Limit Disk
open scoped ENNReal Nat
open Bulk.Roll (Cost fan fan_floor fan_add)


variable [ThermalWindow]

theorem use_blocks :
    ∃ ξ L₀ : ℝ, 0 < ξ ∧ 0 < L₀ ∧ ∀ d : ℕ, 3 ≤ d → ∀ ρ T : ℝ, 1 ≤ ρ →
      (d:ℝ) / ρ < ξ → IsLow ρ T →
        ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n+1:ℝ) ≤ 2*ρ*L^2 →
        ∀ z : Plane, z 0 ≠ 0 → ∀ t : ℕ, t ≤ ⌈1/T⌉₊ →
        ∀ f : ℝ → ℝ, Cost (pad z) (((t+1)/2)*(2*d)) f →
          1/2 ≤ boseMean ρ L T (n+1) (fun _ w => f (projected z w)) := by
  obtain ⟨M,p,q,k₀,hM,hp,hp1,hq,hmask⟩ := adequate
  obtain ⟨R,hR,hfactor⟩ := Bulk.Roll.precise_rate
  obtain ⟨D,ξ,_,hξ,h⟩ := uniform_cut hM hp hp1 hq (by norm_num : (0:ℝ)<1)
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  obtain ⟨L₀,hL₀,h⟩ := h k₀
  refine ⟨ξ/(4*R),L₀,by positivity,hL₀,fun d hd ρ T hρ hdρ hT => ?_⟩
  let b := R*(2*d)
  have hb : 1 ≤ 2*b := by unfold b; have := Nat.mul_pos hR (by omega : 0 < 2*d); omega
  have hbρ : ((2*b:ℕ):ℝ) / ρ < ξ := by
    unfold b
    push_cast
    rw [lt_div_iff₀ (by positivity)] at hdρ
    convert hdρ using 1
    ring
  have hπ : 63/64 ≤ Bulk.RelayShift.factor b (2*d) := by
    refine le_trans ?_ (hfactor b (2*d) le_rfl)
    linarith [pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by omega : 6 ≤ 2*d)]
  have hρ' : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hL := h (2*b) hb ρ T hρ' hbρ hT
  intro L n hl hn hn' z hz t ht f hf
  refine remove_grid hρ (hL₀.trans_le hl) hT.1 hf (fun m hm => ?_)
  obtain ⟨p₀,hp₀⟩ := hL L m n hl hm hn hn'
  refine ⟨p₀,fun P hP => ?_⟩
  obtain ⟨k,inst,s,r,j',J,r₀,ν,q₁,K₁,M₁,rfl,hk,hs,_,hr',hβ,_,_,htJ,_,hj,w,hw,hrare⟩ :=
    hp₀ P hP
  rw [mul_one] at hβ
  have he := ht.trans (Nat.ceil_le.mpr hβ)
  exact grid (Disk.repulsive hρ') hs hT.1 hj hr' htJ
    (hmask k hk) (by omega) hπ hw hrare z hz (extend_cost hf (Nat.mul_le_mul_right _ (by omega)))

end BoseGas2D.Gas.Sheet
