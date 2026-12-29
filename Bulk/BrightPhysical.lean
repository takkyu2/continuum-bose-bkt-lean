module

public import Bulk.BrightCore
public import Bulk.HalfUpper
public import Bulk.DilatePartition

/-! # One half for a pair drawn without replacement from a dilute gas of actual particles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bright
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}


theorem fixed {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      |pairProbability v L T n - 1/2| ≤ ε := by
  obtain ⟨d₁,Q,hd₁,hQ,upper⟩ := Half.fixed_upper hv hA he
  obtain ⟨ω,R,hv'⟩ := Dense.portion hv hi
  let I := strength v
  have hI : 0 < I := hi
  have hr : 0 < R/I := div_pos hv'.radius hI
  let δ := min (1/100) (ε/12)
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨D,K,hD,hK,hl⟩ := concentrated (A/I) hr hv'.fraction hd (min_le_left _ _)
  obtain ⟨d₂,hd₂,hs⟩ := Gap.narrow_physical hv' (max D Q)
    (lt_max_of_lt_left (one_pos.trans_le hD))
  refine ⟨min d₁ d₂,K,by positivity,hK,fun d L T n hd hd' hL hT ht hk hn hn' => ?_⟩
  let b := √(I*d)
  have hb : 0 < b := by unfold b;positivity
  have hb2 : b^2 = I*d := Real.sq_sqrt (by positivity)
  let ρ := d/b^3
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨hρ₀,_,hnar⟩ := hs d hd (le_min_iff.mp hd').2
  obtain ⟨hd0,hq⟩ := max_le_iff.mp hρ₀
  have ht' : 0 < T/b^2 ∧ T/b^2 ≤ A/I := by
    refine ⟨by positivity,?_⟩
    rw [hb2,div_le_div_iff₀ (by positivity) hI]
    linarith only [mul_le_mul_of_nonneg_left ht hI.le]
  have heq : ρ*(b*L)^3 = d*L^3 := by unfold ρ;field_simp
  have hbL : 1 ≤ b*L := hK.trans hk
  have hsize : Q ≤ d*L^3 := by
    rw [← heq]
    exact hq.trans (le_mul_of_one_le_right hρ.le (one_le_pow₀ hbL))
  have hlow : ρ*(b*L)^3/2 ≤ n+1 := by rw [heq];exact_mod_cast hn
  have hupp : (n+1:ℝ) ≤ 2*ρ*(b*L)^3 := by rw [mul_assoc,heq,← mul_assoc];exact_mod_cast hn'
  have h1 := hl ρ hd0 _ hnar _ ht' (b*L) n hk hlow hupp
  rw [pairProbability,Dilate.average hb hv (Normal.scaled_legal hv hb) (Normal.scaled_law hb v) hL hT] at h1
  change 1/2-12*δ ≤ pairProbability v L T n at h1
  have h2 := upper d L T n hd (le_min_iff.mp hd').1 hL hT ht hsize hn hn'
  have h3 : δ ≤ ε/12 := min_le_right _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Bulk.Bright
