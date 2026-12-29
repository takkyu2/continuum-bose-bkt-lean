module

public import Bulk.SheetUse
public import Bulk.RotorCount

/-! # A uniform number of trials on the scale of density divided by temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Phase Limit Disk Classical
open Bulk.Roll (Cost fan)
variable {ρ L T : ℝ} {n u : ℕ} {z : Plane} {f : ℝ → ℝ}

theorem supply (Θ : ℝ) :
    ∃ ρ₀ a L₀ : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < L₀ ∧
      ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
        ∃ l : ℕ, a*(ρ/T) ≤ l ∧ (l:ℝ) ≤ ρ/T ∧
        ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n+1:ℝ) ≤ 2*ρ*L^2 →
        ∀ z : Plane, z 0 ≠ 0 → ∀ f : ℝ → ℝ, Cost (pad z) (2*l) f →
          1/2 ≤ boseMean ρ L T (n+1) (fun _ w => f (projected z w)) := by
  letI : ThermalWindow := ⟨Θ⟩
  obtain ⟨q,L₀,hq,hL₀,h⟩ := use_blocks
  let ξ := min q (1/(1+|Θ|))
  have hξ : 0 < ξ := by unfold ξ;positivity
  have h₁ : 1 ≤ 3*(1+4/ξ) := by linarith [show 0 < 4/ξ by positivity]
  refine ⟨3*(1+4/ξ),ξ/8,L₀,h₁,by positivity,hL₀,fun ρ hρ T ht => ?_⟩
  have hρ' := h₁.trans hρ
  have hT := ht.1
  have hc : ξ ≤ 1/(1+Θ) := by
    refine (min_le_right _ _).trans ?_
    have : 0 < Θ := ht.1.trans_le ht.2
    gcongr
    exact le_abs_self _
  obtain ⟨b,t,hb,ht',hbρ,H⟩ := Bulk.Roll.allocation hξ hc (by linarith : 1+4/ξ ≤ ρ/3) hT ht.2
  have hb' : ((3*b:ℕ):ℝ) / ρ < q := by
    refine lt_of_eq_of_lt ?_ (hbρ.trans_le (min_le_left _ _))
    push_cast
    ring
  have hL := h (3*b) (by omega) ρ T hρ' hb' (low_of_le ht.1 ht.2)
  obtain ⟨htt,H⟩ := H _ (Nat.le_ceil _)
  obtain ⟨lo,hi⟩ := H 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let l := ((t+1)/2)*(3*b)
  refine ⟨l,?_,?_,fun L n hl hn hn' z hz f hf => ?_⟩
  · push_cast at lo
    have e := Nat.mul_le_mul_right b (by omega : t ≤ 2*((t+1)/2))
    have e' : (t:ℝ) * b ≤ 2 * (((t+1)/2:ℕ):ℝ) * b := by exact_mod_cast e
    unfold l
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    rw [show (ρ/3)*(1:ℝ)/T = (ρ/T)/3 by ring] at lo
    linarith only [lo,e']
  · have e : l ≤ t*(3*b) := Nat.mul_le_mul_right _ (by omega)
    refine le_trans (Nat.cast_le.mpr e) ?_
    push_cast at hi ⊢
    rw [show (ρ/3)*(1:ℝ)/T = (ρ/T)/3 by ring] at hi
    linarith only [hi]
  · apply hL L n hl hn hn' z hz t htt f
    rwa [mul_left_comm _ 2]

end BoseGas2D.Gas.Sheet
