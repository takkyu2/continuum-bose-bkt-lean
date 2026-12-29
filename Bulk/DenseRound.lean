module

public import Bulk.DenseCore

/-! # Matching an arbitrary particle decrement by adjusting the cell count -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable {K i k : ℕ} {Q δ : ℝ}

lemma choose_count (hi : 0 < (i:ℝ)) (hQ : 0 < Q)
    (hK : 16 ≤ K) (hδ : 7 ≤ δ*K) (hb : (i:ℝ) * K^3 ≤ Q) :
    ∃ k : ℕ, K ≤ k ∧ (i:ℝ) ≤ Q / k^3 ∧ Q / k^3 ≤ (1+δ) * i := by
  let x : ℝ := (Q/i)^((3:ℝ)⁻¹)
  let k := ⌊x⌋₊
  have hx : 0 < x := by unfold x; positivity
  have he : x^3 = Q/i := by
    unfold x;rw [← Real.rpow_mul_natCast (by positivity)];norm_num
  have hk : K ≤ k := Nat.le_floor (le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hx.le
    (by rw [he,le_div_iff₀ hi,mul_comm];exact hb))
  have hK' : (16:ℝ) ≤ K := by exact_mod_cast hK
  have hk' : (K:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hd : 0 ≤ δ := le_of_not_gt fun ht => by
    linarith [mul_nonpos_of_nonpos_of_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) K)]
  have hlow : (k:ℝ)^3 ≤ Q/i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hx.le) 3).trans_eq he
  refine ⟨k,hk,(le_div_iff₀' (by positivity)).mpr ((le_div_iff₀ hi).mp hlow),?_⟩
  rw [div_le_iff₀ (by positivity),mul_right_comm,← div_le_iff₀ hi,← he]
  have hu : x ≤ (k:ℝ)+1 := (Nat.lt_floor_add_one x).le
  refine (pow_le_pow_left₀ hx.le hu 3).trans ?_
  have hdk : 7 ≤ δ*k := hδ.trans (mul_le_mul_of_nonneg_left hk' hd)
  have h1 : (1:ℝ) ≤ k := by linarith
  have h₂ := one_le_pow₀ h1 (n:=2)
  have h₃ := mul_le_mul_of_nonneg_left h1 hk0.le
  nlinarith [mul_le_mul_of_nonneg_right hdk (sq_nonneg (k:ℝ))]

end Bulk.Dense
