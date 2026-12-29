module

public import Bulk.PearlTail
public import Bulk.BrightPhysical
public import Bulk.RibbonCorollary

/-! # A uniform limiting distribution for the normalized physical tagged length -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pearl
open MeasureTheory Set Classical Half
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {n : ℕ} {x y z t a b c ε η δ h d L T A : ℝ}


lemma uniform (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 2 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ),
    IsRepulsive v → 0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ →
    K ≤ ((n+1:ℕ):ℝ) → Dominated v L T n ε := by
  obtain ⟨δ,K,hδ,hK,h⟩ := Ribbon.envelope he
  refine ⟨δ,K,hδ,hK,fun v L T n hv hl ht hi hn f hf hc => ?_⟩
  have h1 := h v L T n hv hl ht hi hn f hf.zero (fun _ _ => hf.slope) hc
  have h2 : Ribbon.fraction n L T ≤ 1 := by
    have hp := critical_pos
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  exact h1.trans (add_le_add_left
    (sub_nonneg.mp (Ribbon.segment_le hf (le_max_left _ _) le_rfl h2).1) _)

lemma box (hv : IsRepulsive v) (hi : 0 < strength v) (hδ : 0 < δ)
    {K : ℝ} (hK : 2 ≤ K) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (d L : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      1 ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ ∧ K ≤ ((n+1:ℕ):ℝ) := by
  obtain ⟨ω,R,hv'⟩ := Dense.portion hv hi
  obtain ⟨d₁,hd₁,hs⟩ := Gap.narrow_physical hv' (2*K) (by linarith)
  refine ⟨min d₁ (δ/(2*strength v^3)),by positivity,fun d L n hd hd' hL hk hn hn' => ?_⟩
  obtain ⟨ha,hb⟩ := le_min_iff.mp hd'
  constructor
  · have h1 := (div_le_iff₀ (by positivity : 0 < L^3)).mpr hn'
    rw [le_div_iff₀ (by positivity)] at hb
    exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ strength v^3)).trans (by linarith)
  obtain ⟨hρ,hb',_⟩ := hs d hd ha
  let b := √(strength v*d)
  have hbpos : 0 < b := hb'
  have heq : d/b^3*(b*L)^3 = d*L^3 := by field_simp
  have hsize : 2*K ≤ d*L^3 := by
    rw [← heq]
    exact hρ.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk))
  linarith

theorem fixed {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      |tagMean v L T n (fun j => if z < (j:ℝ)/((n+1:ℕ):ℝ) then 1 else 0) - (1-z)| ≤ ε := by
  let h := ε/2
  let η := h^3/24
  have hh : 0 < h := half_pos he
  have hη : 0 < η := by unfold η;positivity
  obtain ⟨δ,Q,hδ,hQ,hu⟩ := uniform hη
  obtain ⟨d₁,hd₁,hb⟩ := box hv hi hδ hQ
  obtain ⟨d₂,K,hd₂,hK,hp⟩ := Bright.fixed hv hi hA hη
  refine ⟨min d₁ d₂,K,by positivity,hK,fun d L T n hd hd' hl ht ha hk hn hn' z hz hz' => ?_⟩
  obtain ⟨ha',hb'⟩ := le_min_iff.mp hd'
  obtain ⟨hi',hq⟩ := hb d L n hd ha' hl (hK.trans hk) hn hn'
  have hN : 0 < n := by
    have : 2 ≤ n+1 := by exact_mod_cast hQ.trans hq
    omega
  have hlow := (abs_le.mp (hp d L T n hd hb' hl ht ha hk hn hn')).1
  have hlow' : 1/2-η ≤ mean v L T n (fun t => t) :=
    le_trans (by linarith) (Ribbon.pair_tag hv hl ht hN)
  have h1 := tail_error hv hl ht (hu v L T n hv hl ht hi' hq) hlow' hh
    (by unfold η;exact le_of_eq (by ring)) hz hz'
  exact h1.trans (by unfold h; linarith)

end Bulk.Pearl
