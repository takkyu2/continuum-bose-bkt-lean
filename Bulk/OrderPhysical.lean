module

public import Bulk.OrderShort
public import Bulk.OrderRead

/-! # Approximation of the actual ranked lengths by a finite uniform permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

def actual (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (F : (ℕ → ℝ) → ℝ) :=
  boseMean v L T (n+1) fun π _ => F (ranked π)

lemma transfer (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T) (hF : Test F 1)
    [NeZero k] (hd : 0 < δ) (hk : (k:ℝ)⁻¹ ≤ δ^3) (n : ℕ) :
    |actual v L T n F - Ewens.physical v L T n (read F (Fin k))| ≤
      δ + 2 * boseMean v L T (n+1) (fun π _ => short (orbit π) δ) := by
  let G (π : Perm (Fin (n+1))) := Ewens.expectation (Ewens.flat _) (read F (Fin k)) π
  let H (π : Perm (Fin (n+1))) := δ + 2 * short (orbit π) δ
  have h (π : Perm (Fin (n+1))) : |F (ranked π) - G π| ≤ H π :=
    empirical_test (Fin k) hF hd (by simpa only [Fintype.card_fin] using hk) π
  have h1 := Tag.mono (n:=n+1) hv hl ht (F:=fun π => F (ranked π))
    (G:=fun π => G π + H π) fun π => sub_le_iff_le_add'.mp (abs_le.mp (h π)).2
  have h2 := Tag.mono (n:=n+1) hv hl ht (F:=G)
    (G:=fun π => F (ranked π) + H π) fun π => by linarith [(abs_le.mp (h π)).1]
  simp only [H,Tag.add,Tag.scale,Tag.mean_const hv hl ht] at h1 h2
  unfold G at h1 h2
  unfold actual Ewens.physical
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem approximation (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A)
    (hd : 0 < δ) (hd' : δ ≤ 1) [NeZero k] (hk : (k:ℝ)⁻¹ ≤ δ^3) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F, Test F 1 → |actual v L T n F - uniform k F| ≤ 6*δ := by
  obtain ⟨D₁,K₁,hD₁,hK₁,h1⟩ := Pearl.fixed hv hi hA hd
  obtain ⟨D₂,K₂,hD₂,hK₂,h2⟩ := Ewens.fixed (Fin k) hv hi hA hd
  refine ⟨min D₁ D₂,max K₁ K₂,by positivity,hK₁.trans (le_max_left _ _),
    fun d L T n hd0 hd1 hl ht ha hb hn hn' F hF => ?_⟩
  have h₁ : |Pearl.mean v L T n (Pearl.tail δ) - (1-δ)| ≤ δ :=
    h1 d L T n hd0 (le_min_iff.mp hd1).1 hl ht ha (max_le_iff.mp hb).1 hn hn' δ hd.le hd'
  have h₂ := h2 d L T n hd0 (le_min_iff.mp hd1).2 hl ht ha (max_le_iff.mp hb).2 hn hn'
    (read F _) (hF.bounded _)
  rw [read_uniform] at h₂
  have h₃ := transfer hv hl ht hF hd hk n
  have h₄ := short_physical hv hl ht n δ
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end Bulk.PD
