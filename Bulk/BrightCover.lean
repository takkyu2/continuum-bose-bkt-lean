module

public import Bulk.BrightPick

/-! # Exact covering of every sufficiently large torus by one full block -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bright
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}


def level {b : ℕ} (H : ℝ) (i : Fin (b^2+1)) := max 1 (i.val:ℝ) * H

theorem cover (hb : Base b) (hH : 1 ≤ H) (hA : 1 ≤ A) (hL : 100*(b:ℝ)*H ≤ L) :
    ∃ (i : Fin (b^2+1)) (l : ℕ), 100 ≤ b^l ∧
      level H i ≤ (L / (↑(b^l:ℕ):ℝ))^2 * A ∧
      (L / (↑(b^l:ℕ):ℝ))^2 * A ≤ 4 * level H i := by
  have h1 : 24 ≤ (b:ℝ) := by exact_mod_cast hb.1
  have hb' : 1 < (b:ℝ) := by linarith
  have hb0 := zero_lt_one.trans hb'
  have hH0 := one_pos.trans_le hH
  have hL1 : H ≤ L := by nlinarith
  have hL0 := hH0.trans_le hL1
  have hA0 := one_pos.trans_le hA
  have hr : 1 ≤ L^2*A/H := by
    rw [le_div_iff₀ hH0,one_mul]
    exact hL1.trans ((le_self_pow₀ (hH.trans hL1) (by decide : (2:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) hA))
  obtain ⟨l,hl,hu⟩ := exists_nat_pow_near hr (show (1:ℝ) < (b:ℝ)^2 by nlinarith)
  let k : ℝ := ↑(b^l:ℕ)
  have hk : 0 < k := by unfold k;push_cast;positivity
  have he : ((b:ℝ)^2)^l = k^2 := by
    unfold k
    rw [Nat.cast_pow,← pow_mul,← pow_mul,Nat.mul_comm]
  rw [he,le_div_iff₀ hH0] at hl
  rw [pow_succ ((b:ℝ)^2) l,he,div_lt_iff₀ hH0] at hu
  let z := (L/k)^2*A/H
  have hz : 1 ≤ z := by
    unfold z
    rw [le_div_iff₀ hH0,one_mul,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hl]
  have hz' : z < (b:ℝ)^2 := by
    unfold z
    rw [div_lt_iff₀ hH0,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [hu]
  have h100 : 100 ≤ b^l := by
    have hs : L/k ≤ (b:ℝ)*H := by
      apply le_of_sq_le_sq _ (by positivity)
      have h3 := (div_lt_iff₀ hH0).mp hz'
      exact (le_mul_of_one_le_right (sq_nonneg (L/k)) hA).trans
        (h3.le.trans (by rw [mul_pow];gcongr;nlinarith))
    have h4 : 100 ≤ k := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (b:ℝ)*H)
      linarith only [hL,(div_le_iff₀ hk).mp hs]
    exact_mod_cast (show (100:ℝ) ≤ ↑(b^l:ℕ) from h4)
  let u := ⌊z⌋₊
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from Nat.le_floor (by simpa using hz))
  have hu2 : (u:ℝ) ≤ z := Nat.floor_le (zero_le_one.trans hz)
  have hu3 : (u:ℝ) < (b:ℝ)^2 := hu2.trans_lt hz'
  let i : Fin (b^2+1) := ⟨u,Nat.lt_succ_of_le (by exact_mod_cast hu3.le)⟩
  have hi : level H i = u * H := by change max 1 (u:ℝ) * H = _;rw [max_eq_right hu1]
  refine ⟨i,l,?_,?_,?_⟩
  · exact h100
  · rw [hi]; exact (le_div_iff₀ hH0).mp hu2
  rw [hi,← mul_assoc]
  exact (div_le_iff₀ hH0).mp (by change z ≤ 4*(u:ℝ);linarith [show z < (u:ℝ)+1 from Nat.lt_floor_add_one z])

end Bulk.Bright
