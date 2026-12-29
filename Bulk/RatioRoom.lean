module

public import Bulk.RatioScan

/-! # Choosing a fixed number of particles before increasing the volume -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open Filter Topology
variable {Z : ℕ → ℝ} {k n m : ℕ} {δ x a C T : ℝ}

lemma room {d α C e : ℝ} (hd : 0 < d) (hα : 0 < α) (hC : 0 < C) (he : 0 < e) (k : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L : ℝ, K ≤ L → (k:ℝ) ≤ α*d*L^3 ∧ k*(C/L^3) ≤ e := by
  refine ⟨max 1 (max (k/(α*d)) (k*C/e)),le_max_left _ _,fun L hL => ?_⟩
  obtain ⟨hl,h⟩ := max_le_iff.mp hL
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (h.trans (le_self_pow₀ hl (by norm_num : (3:ℕ) ≠ 0)))
  have hp := one_pos.trans_le hl
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact ⟨(div_le_iff₀' (by positivity)).mp h₁,(div_le_iff₀' he).mp h₂⟩

lemma width {H d : ℝ} (hH : 0 < H) (hd : 0 < d) :
    ∃ k : ℕ, 0 < k ∧ H ≤ k*Real.sqrt d := by
  have hs : 0 < Real.sqrt d := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (H/Real.sqrt d)
  exact ⟨k,by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk),
    ((div_lt_iff₀ hs).mp hk).le⟩

lemma fits {α d L : ℝ} (ha : α ≤ 1/8) (hd : 0 < d) (hl : 0 < L)
    (h : (k:ℝ) ≤ α*d*L^3) (hk : 0 < k) (hn : d*L^3/2 ≤ n+1) (hn' : (n+1:ℝ) ≤ 2*d*L^3) :
    k ≤ n+1 ∧ ((n+k:ℕ):ℝ) ≤ 4*d*L^3 ∧
      ((d*L^3/2 ≤ ((n+k:ℕ):ℝ) ∧ ((n+k:ℕ):ℝ) ≤ 2*d*L^3) ∨
       (2*d*L^3/2 ≤ ((n+k:ℕ):ℝ) ∧ ((n+k:ℕ):ℝ) ≤ 2*(2*d)*L^3)) := by
  have h₁ := mul_le_mul_of_nonneg_right ha (show 0 ≤ d*L^3 by positivity)
  have h₂ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₃ : 0 < d*L^3 := by positivity
  have h₄ : k ≤ n+1 := by exact_mod_cast (show (k:ℝ) ≤ n+1 by linarith)
  push_cast
  refine ⟨h₄,by linarith,?_⟩
  rcases le_total ((n:ℝ)+k) (2*d*L^3) with he|he
  · exact .inl ⟨by linarith,he⟩
  · exact .inr ⟨by linarith,by linarith⟩

end Bulk.AddOne
