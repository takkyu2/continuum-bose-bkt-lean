module

public import Bulk.RotorSpeed

/-! # Trial counts of order density times length times inverse temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open Classical RelayShift

lemma allocation {Θ ξ ρ T : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1/(1+Θ)) (hρ : 1+4/ξ ≤ ρ)
    (hT : 0 < T) (ht : T ≤ Θ) :
    ∃ b t : ℕ, 1 ≤ b ∧ 1 ≤ t ∧ (b:ℝ)/ρ < ξ ∧ ∀ r : ℕ, 1/T ≤ (r:ℝ) → t ≤ r ∧
      ∀ (a L : ℝ) (m : ℕ), 0 < a → 0 < L → a*L ≤ m → (m:ℝ) ≤ L →
        (a*ξ/4)*(ρ*L/T) ≤ (t*(m*b):ℕ) ∧ ((t*(m*b):ℕ):ℝ) ≤ ρ*L/T := by
  have hΘ := hT.trans_le ht
  have hρ' : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have h4 : 4 < ξ * ρ := by rw [mul_comm,← div_lt_iff₀ hξ];linarith
  let b : ℕ := ⌊ξ*ρ/2⌋₊
  let t : ℕ := ⌈1/T⌉₊
  have hb' : ξ*ρ/4 ≤ (b:ℝ) := by
    have h : ξ * ρ / 2 < (b:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hb0 : 1 ≤ b := by exact_mod_cast (show (1:ℝ) ≤ b by linarith)
  have hb : (b:ℝ) ≤ ξ*ρ/2 := Nat.floor_le (by positivity)
  have ht' : 1/T ≤ (t:ℝ) := Nat.le_ceil _
  have ht0 : 1 ≤ t := Nat.ceil_pos.mpr (by positivity)
  have ht1 : (t:ℝ) ≤ (1+Θ)/T := by
    have ht2 : (t:ℝ) < 1/T+1 := Nat.ceil_lt_add_one (by positivity)
    refine ht2.le.trans ?_
    rw [add_div]
    exact add_le_add le_rfl ((one_le_div hT).mpr ht)
  refine ⟨b,t,hb0,ht0,(div_lt_iff₀ hρ').mpr (by linarith),
    fun r hr => ⟨Nat.ceil_le.mpr hr,fun a L m ha hL hm hm' => ?_⟩⟩
  push_cast
  constructor
  · refine le_trans ?_ (mul_le_mul ht' (mul_le_mul hm hb' (by positivity) (by positivity))
      (by positivity) (by positivity))
    exact le_of_eq (by ring)
  have hb1 : (b:ℝ) ≤ (1/(1+Θ))*ρ :=
    le_trans (by linarith) (mul_le_mul_of_nonneg_right hξ' hρ'.le)
  refine (mul_le_mul ht1 (mul_le_mul hm' hb1 (by positivity) hL.le)
    (by positivity) (by positivity)).trans_eq ?_
  field_simp

lemma loss_choice {b t : ℕ} (hb : 1 ≤ b) (ht : 1 ≤ t) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (t:ℝ)*(4*b*δ) ≤ 1/2 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨1/(8*b*t),by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),one_mul]
    nlinarith
  field_simp
  norm_num

end Bulk.Roll
