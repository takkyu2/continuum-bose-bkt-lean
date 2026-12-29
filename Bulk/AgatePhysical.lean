module

public import Bulk.AgateCore
public import Bulk.DilatePartition

/-! # A relative lower bound in any sufficiently probable event of physical windings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Agate
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow Bright Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}

theorem all_events {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K t : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ 0 < t ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ E : Event, 1 < prob E v L T (n+1)*(t*(Real.sqrt (strength v*d)*L)^3) →
        1/2-ε ≤ meanOn v L T E (Half.fraction (n:=n)) := by
  obtain ⟨ω,R,hv'⟩ := Dense.portion hv hi
  let I := strength v
  have hI : 0 < I := hi
  have hr : 0 < R/I := div_pos hv'.radius hI
  let δ := min (1/100) (ε/12)
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨D,K,t,hD,hK,ht₀,hl⟩ := Agate.concentrated (A/I) hr hv'.fraction hd (min_le_left _ _)
  obtain ⟨d₂,hd₂,hs⟩ := Gap.narrow_physical hv' D (one_pos.trans_le hD)
  refine ⟨d₂,K,t,hd₂,hK,ht₀,fun d L T n hd hd' hL hT ht hk hn hn' E he => ?_⟩
  let b := √(I*d)
  have hb : 0 < b := by unfold b;positivity
  have hb2 : b^2 = I*d := Real.sq_sqrt (by positivity)
  let ρ := d/b^3
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨hρ₀,_,hnar⟩ := hs d hd hd'
  have ht' : 0 < T/b^2 ∧ T/b^2 ≤ A/I := by
    refine ⟨by positivity,?_⟩
    rw [hb2,div_le_div_iff₀ (by positivity) hI]
    linarith only [mul_le_mul_of_nonneg_left ht hI.le]
  have heq : ρ*(b*L)^3 = d*L^3 := by unfold ρ;field_simp
  have hlow : ρ*(b*L)^3/2 ≤ n+1 := by rw [heq];exact_mod_cast hn
  have hupp : (n+1:ℝ) ≤ 2*ρ*(b*L)^3 := by rw [mul_assoc,heq,← mul_assoc];exact_mod_cast hn'
  have h1 := hl ρ hρ₀ _ hnar _ ht' (b*L) n hk hlow hupp E
  unfold meanOn prob value at h1
  have ha := Dilate.average hb hv (Normal.scaled_legal hv hb) (Normal.scaled_law hb v) hL hT
  rw [ha,ha] at h1
  have h₃ : δ ≤ ε/12 := min_le_right _ _
  exact le_trans (by linarith only [h₃] : 1/2-ε ≤ 1/2-12*δ) (h1 he)

end Bulk.Agate
