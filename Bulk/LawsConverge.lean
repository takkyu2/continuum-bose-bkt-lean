module

public import Bulk.LawsBound

/-! # The actual ranked cycle lengths converge to Poisson–Dirichlet(1) -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

lemma choose_size (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ)⁻¹ ≤ δ^3 ∧
      ∀ F, Test F 1 → |uniform k F - pdOne F| ≤ δ := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ/4 by positivity)
    (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨k,hk⟩ := exists_nat_gt (max (1/δ^3) (2*(m:ℝ)/δ))
  have h1 := (max_lt_iff.mp hk).1
  have h2 := (max_lt_iff.mp hk).2
  have hp : 0 < (k:ℝ) := lt_trans (by positivity) h1
  have hkp : 0 < k := by exact_mod_cast hp
  refine ⟨k,hkp,?_,fun F hf => (uniform_limit hf hkp m).trans ?_⟩
  · rw [← one_div,div_le_iff₀ hp]
    exact ((div_lt_iff₀ (by positivity)).mp h1).le.trans_eq (mul_comm _ _)
  rw [div_lt_iff₀ hd] at h2
  have h3 : (m:ℝ)/k ≤ δ/2 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

theorem converge (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F, Test F 1 → |actual v L T n F - pdOne F| ≤ ε := by
  let δ := min 1 (ε/7)
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨k,hk,hs,hp⟩ := choose_size hd
  letI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨D,K,hD,hK,h⟩ := approximation hv hi hA hd (min_le_left _ _) hs
  refine ⟨D,K,hD,hK,fun d L T n hd hd' hl ht ha hb hn hn' F hF => ?_⟩
  refine (abs_sub_le _ (uniform k F) _).trans
    ((add_le_add (h d L T n hd hd' hl ht ha hb hn hn' F hF) (hp F hF)).trans ?_)
  linarith [show δ ≤ ε/7 from min_le_right _ _]

end Bulk.PD
