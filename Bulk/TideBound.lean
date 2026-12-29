module

public import Bulk.TideEstimate

/-! # Uniform thermal parameters for long-cycle packing -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tide
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal Fen
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}
    {f : Space → ℝ} {π : Perm (Fin n)} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) (hC : 0 ≤ C) :
    ∃ B d₀ θ ζ A u c : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < u ∧ 0 < c ∧
      ∀ (d T : ℝ) (k : ℕ), 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d →
      16*(d*strength v/T)*k ≤ C + Real.log k →
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hT : 0 < T) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
        d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → b ≤ 2*(A/√d) → d*b^3 ≤ ζ →
        Separated L (A/√d) O → (∀ j, Metric.ball (O j) (A/√d) ⊆ cell L) →
        trace hv hL hT (miss (n:=n) L (A/√d) b (target m u d) O k) ≤
          fac (-(c*(d/T)*target m u d)) * Surf.Z v L T n := by
  obtain ⟨B,D,θ,δ,w,J,hB,hD,hθ,hδ,hw,_,hL⟩ := Dune.bound hv hi
  obtain ⟨B',H,hB',hH,hF⟩ := Fen.bound hv hi
  let A := max H J
  have hA : 4 ≤ A := hH.trans (le_max_left _ _)
  have ha : 0 < A := by linarith
  let u := w/4
  have hu : 0 < u := by unfold u;positivity
  let ε := min 1 (u/(2048*A^3))
  have hε : 0 < ε := by unfold ε;positivity
  have he : 2048*A^3*ε ≤ u := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨θ',ζ,hθ',hζ,hP⟩ := hF A ε (le_max_left _ _) hε
  obtain ⟨η,hη,hS⟩ := Shore.local_bound hε hC zero_lt_one
  let c := rate (strength v) δ
  have hc : 0 < c := rate_pos hi hδ
  have hz := critical_pos
  have h₁ := zero_lt_one.trans_le hB'
  let d₀ := min D (min (1/B') (η/(strength v)^3))
  let θ₀ := min (min θ θ') (min (ε/critical) (min 1 ((strength v*(c*u/2/strength v))^2)))
  refine ⟨max B B',d₀,θ₀,ζ,A,u,c,hB.trans (le_max_left _ _),by unfold d₀;positivity,
    by unfold θ₀;positivity,hζ,hA,hu,hc,?_⟩
  intro d T k hd hd' ht ht' hk
  obtain ⟨h₀,h₂⟩ := le_min_iff.mp hd'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hbd : B'*d ≤ 1 := (mul_comm _ _).le.trans ((le_div_iff₀ h₁).mp h₃)
  have hd₁ := (le_mul_of_one_le_left hd.le hB').trans hbd
  have hT := (mul_le_mul_of_nonneg_right (le_max_left B B') hd.le).trans ht
  have hT' := (mul_le_mul_of_nonneg_right (le_max_right B B') hd.le).trans ht
  have htp := (hd.trans_le (le_mul_of_one_le_left hd.le hB)).trans_le hT
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp (le_refl θ₀)
  obtain ⟨h₇,h₈⟩ := le_min_iff.mp h₅
  obtain ⟨h₉,h₁₀⟩ := le_min_iff.mp h₆
  obtain ⟨hc₁,hc₂⟩ := le_min_iff.mp h₁₀
  have hcrit : critical*(√T)^3 ≤ ε*d := by
    exact le_trans (mul_le_mul_of_nonneg_left ht' hz.le)
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right ((mul_comm _ _).le.trans ((le_div_iff₀ hz).mp h₉)) hd.le)
  obtain ⟨L₀,_,h₁₁⟩ := hS v d T k hv hi hd htp
    (hcrit.trans (mul_le_of_le_one_left hd.le (min_le_left _ _)))
    ((le_div_iff₀ (by positivity)).mp h₄) (by norm_num <;> linarith)
  filter_upwards [hL d T hd h₀ hT (ht'.trans (mul_le_mul_of_nonneg_right h₇ hd.le)),
    hP d T hd hbd hT' (ht'.trans (mul_le_mul_of_nonneg_right h₈ hd.le)),
    eventually_ge_atTop L₀] with L hl hp h₀'
  intro hL' hT'' n m O b hn hn' hm hb hb' hz' h hO
  have hln := hl n hn (hn'.trans (by nlinarith [show 0 < d*L^3 by positivity]))
  rw [show w = 4*u by unfold u;ring] at hln
  exact estimate hv hi hd hT'' hL' ha (le_max_right _ _) hδ hu hε he hcrit hb' h hO
    (high hd htp hi hd₁ hm hu hc ht' hc₁ hc₂)
    hln (hp n m O b hn' hm hb hz' h) (h₁₁ L n h₀' hn')

end Bulk.Tide
