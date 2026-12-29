module

public import Bulk.GaleRank

/-! # Independent Poisson–Dirichlet ranks with arbitrary winding observations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gale
open Wire Classical Finset Function Ewens Half.Flux
open scoped ENNReal

variable {J : Type} [Fintype J] [DecidableEq J] {n k : ℕ}
    {v : Space → ℝ≥0∞} {L T d A ε c η M δ : ℝ}

open PD MeasureTheory

theorem converge (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F : Wind → (ℕ → ℝ) → ℝ, (∀ w, PD.Test (F w) 1) →
      |mean (n:=n+1) v L T (fun w π => F w (ranked π)) -
        mean (n:=n+1) v L T (fun w _ => pdOne (F w))| ≤ ε := by
  let δ := min 1 (ε/7)
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨k,hk,hs,hp⟩ := choose_size hd
  letI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨D₁,K₁,hD₁,hK₁,h1⟩ := Pearl.fixed hv hi hA hd
  obtain ⟨D₂,K₂,hD₂,hK₂,h2⟩ := Gale.joint (Fin k) hv hi hA hd
  refine ⟨min D₁ D₂,max K₁ K₂,by positivity,hK₁.trans (le_max_left _ _),
    fun d L T n hd0 hd1 hl ht ha hb hn hn' F hF => ?_⟩
  have h₁ : |Pearl.mean v L T n (Pearl.tail δ) - (1-δ)| ≤ δ :=
    h1 d L T n hd0 (le_min_iff.mp hd1).1 hl ht ha (max_le_iff.mp hb).1 hn hn' δ hd.le (min_le_left _ _)
  have h₂ := h2 d L T n hd0 (le_min_iff.mp hd1).2 hl ht ha (max_le_iff.mp hb).2 hn hn'
    (fun w => read (F w) _) (fun w => (hF w).bounded _)
  simp only [read_uniform] at h₂
  have h₃ := Gale.transfer hv hl ht hF hd hs n
  have h₄ := short_physical hv hl ht n δ
  have h₅ := compare_pd hv hl ht hF hd (fun w => hp _ (hF w)) (n+1)
  have h₆ : δ ≤ ε/7 := min_le_right _ _
  rw [abs_le] at h₁ h₂ h₃ h₅ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem ranked_joint (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F : Wind → (ℕ → ℝ) → ℝ, (∀ w x, 0 ≤ F w x ∧ F w x ≤ 1) →
      (∀ w x y, Summable (fun i => |x i - y i|) → |F w x - F w y| ≤ ∑' i, |x i - y i|) →
      |boseMean v L T (n+1) (fun π u => F (∑ i, u i) (cycleFractions π)) -
        boseMean v L T (n+1) (fun _ u => ∫ a, F (∑ i, u i) (stickFractions a) ∂stickLaw)| ≤ ε := by
  obtain ⟨D,K,hD,hK,h⟩ := Gale.converge hv hi hA he
  refine ⟨D,K,hD,hK,fun d L T n hd hd' hl ht ha hb hn hn' F hF hLip => ?_⟩
  have hTest (w) : PD.Test (F w) 1 := by
    refine ⟨zero_le_one,fun _ => hF w _,?_⟩
    intro x y hx hy
    rw [one_mul]
    exact hLip w x y (hx.diff hy)
  simp_rw [cycle_eq]
  exact h d L T n hd hd' hl ht ha hb hn hn' F hTest

end Bulk.Gale
