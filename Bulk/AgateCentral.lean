module

public import Bulk.AgatePhysical
public import Bulk.FibreUpper

/-! # Every individual central winding has enough mass for the pair lower bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Agate
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow Bright Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}
open Half.Fibre Half.Flux

variable {d t u : ℝ}

lemma threshold (hb : 0 < u) (hc : 0 < c) (ht : 0 < t) (hd : 0 < d) (hT : 0 < T) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, 1 < c/(Real.sqrt (d*L/T))^3 * (t*(u*L)^3) := by
  let a := (d/T)^2/(c*(t*u^3))
  refine ⟨max 1 (max (T/d) (a+1)),le_max_left _ _,fun L hL => ?_⟩
  simp only [max_le_iff] at hL
  have hL' := one_pos.trans_le hL.1
  have hz : 1 ≤ d*L/T := by
    rw [le_div_iff₀ hT,one_mul]
    exact (div_le_iff₀' hd).mp hL.2.1
  have hr : 1 ≤ Real.sqrt (d*L/T) := Real.one_le_sqrt.mpr hz
  have hr' := one_pos.trans_le hr
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity),one_mul]
  refine lt_of_le_of_lt (pow_le_pow_right₀ hr (by decide : (3:ℕ) ≤ 4)) ?_
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (one_pos.trans_le hz).le]
  have h : (d/T)^2/(c*(t*u^3)) < L := lt_of_lt_of_le (lt_add_one a) hL.2.2
  rw [div_lt_iff₀ (by positivity)] at h
  rw [mul_div_right_comm,mul_pow]
  exact (mul_lt_mul_of_pos_right h (by positivity : 0 < L^2)).trans_eq (by ring)

theorem central_lower (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (hH : 0 < H)
    (he : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ w : Wind, Central H (d*L/T) w → 1/2-ε ≤ cond v L T w (Half.fraction (n:=n)) := by
  obtain ⟨d₁,c,hd₁,hc,h₁⟩ := lower_centre hv hi hA hH
  obtain ⟨d₂,K,t,hd₂,_,ht,h₂⟩ := all_events hv hi hA he
  refine ⟨min d₁ d₂,by positivity,fun d T hd hd' hT hT' => ?_⟩
  obtain ⟨hl,hr⟩ := le_min_iff.mp hd'
  let u := Real.sqrt (strength v*d)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨P,hP,hp⟩ := h₁ d T hd hl hT hT'
  obtain ⟨Q,_,hq⟩ := threshold hu hc ht hd hT
  refine ⟨max P (max Q (K/u)),hP.trans (le_max_left _ _),fun L n hL hn hn' w hw => ?_⟩
  simp only [max_le_iff] at hL
  have hL' := (one_pos.trans_le hP).trans_le hL.1
  have hw' := hp L n hL.1 (by exact_mod_cast hn) (by exact_mod_cast hn') w hw
  rw [← single]
  refine h₂ d L T n hd hr hL' hT hT' ((div_le_iff₀' hu).mp hL.2.2) hn hn' {w} ?_
  rw [point]
  exact (hq L hL.2.1).trans_le (mul_le_mul_of_nonneg_right hw' (by positivity))

end Bulk.Agate
