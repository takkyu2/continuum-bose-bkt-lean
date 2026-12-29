module

public import Gas.LongWind

/-! # In a large low-temperature box, a winding cycle of at least linear length is very likely -/

public section
open MeasureTheory Set Filter Topology

namespace BoseGas2D.Gas.Disk

theorem winding_cycles (Θ : ℝ) :
    ∃ ρ₀ C : ℝ, 1 ≤ ρ₀ ∧ 0 < C ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ ε L₀ : ℝ, 0 < ε ∧ 0 < L₀ ∧ 1/2 ≤ 1 - C*(T/ρ) ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L ^ 2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
          1 - C*(T/ρ) ≤ windCycleProb ρ L T (n+1) (ε*L) := by
  obtain ⟨ρ₀,_,C,_,hρ₀,_,hC,_,H⟩ := winding_points Θ
  refine ⟨max ρ₀ (4*C*Θ),2*C,le_max_of_le_left hρ₀,by positivity,fun ρ hρs T ht => ?_⟩
  obtain ⟨hρ',hθ⟩ := max_le_iff.mp hρs
  have hρ := hρ₀.trans hρ'
  have hρp := one_pos.trans_le hρ
  have hT := ht.1
  obtain ⟨L₁,hL₁,h⟩ := H ρ hρ' T ht
  obtain ⟨ε,D,d,hε,hD,hd,hdet⟩ := Record.detection hρ hT
  let L₂ := D/(C*(T/ρ))/d
  have h₂ (L : ℝ) (hL : L₂ ≤ L) : D * Real.exp (-(d*L)) ≤ C*(T/ρ) := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
    rw [← div_le_iff₀ (by positivity : 0 < C*(T/ρ))]
    unfold L₂ at hL
    linarith [(div_le_iff₀ hd).mp hL, Real.add_one_le_exp (d*L)]
  refine ⟨ε,max L₁ (max 1 L₂),hε,lt_max_of_lt_left hL₁,?_,fun n L hL hge hle => ?_⟩
  · have ha : 2*C*(T/ρ) ≤ 1/2 := by
      rw [← mul_div_assoc,div_le_iff₀ hρp]
      linarith [mul_le_mul_of_nonneg_left ht.2 hC.le]
    linarith
  obtain ⟨h₁,hL1,hL₂⟩ : L₁ ≤ L ∧ 1 ≤ L ∧ L₂ ≤ L := by simpa only [max_le_iff] using hL
  have hw : windProb ρ L T (n+1) 0 ≤ C*(T/ρ) := by simpa using (h n L h₁ hge hle 0).1
  have h' := h₂ L hL₂
  rw [← neg_mul] at h'
  refine le_trans ?_ (hdet L hL1 n (by simpa using hle))
  linarith

end BoseGas2D.Gas.Disk
