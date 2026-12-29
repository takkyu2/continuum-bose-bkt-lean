module

public import Bulk.NearIdealTwist
public import Bulk.TwistFormula

/-! # Uniform stiffness up to a fixed fraction of the ideal transition temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.NearIdeal
open MeasureTheory Finset
open scoped ENNReal Nat
open Filter Topology
variable {v : Space → ℝ≥0∞} {L T ρ ε Δ d D a c : ℝ} {n N : ℕ}



lemma convention (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) :
    T/L * boseMean v L T (n+1) (fun _ u => projected z u ^ 2) =
      2*(((n+1:ℕ):ℝ)/L^3)*stiffness v L T (n+1) z := by
  rw [((Vector.directional hv hL hT (n+1)).2.2.2 z).1]
  field_simp

lemma response (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (ha : 0 < a) (hl : ρ*L^3/2 ≤ ((n+1:ℕ):ℝ)) (h : twistBounds v ρ L T n a)
    (z : Space) :
    a/2*ρ*‖z‖^2 ≤ 2*(((n+1:ℕ):ℝ)/L^3)*stiffness v L T (n+1) z ∧
    2*(((n+1:ℕ):ℝ)/L^3)*stiffness v L T (n+1) z ≤ 2*(((n+1:ℕ):ℝ)/L^3)*‖z‖^2 := by
  have hh : ρ/2 ≤ ((n+1:ℕ):ℝ)/L^3 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hx : a/2*‖z‖^2 ≤ stiffness v L T (n+1) z := by simpa using (h z).1
  refine ⟨?_,mul_le_mul_of_nonneg_left (Vector.upper hv hL hT (n+1) z).2 (by positivity)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ a*‖z‖^2 by positivity)]

theorem stiffness_bound {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    let Δ := 1 - (1-ε)^(3/2:ℝ)
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ T : ℝ, 0 < ρ → ρ ≤ ρ₀ → 0 < T → T ≤ (1-ε)*idealTemperature ρ →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → |((n+1:ℕ):ℝ)/(ρ*L^3)-1| ≤ Δ/8 →
    c ≤ superfluidFraction v L T (n+1) ∧ twistBounds v ρ L T n (2*c) ∧
    ∀ z : Space, let Y := T/L * boseMean v L T (n+1) (fun _ u => projected z u ^ 2)
      c*ρ*‖z‖^2 ≤ Y ∧ Y = 2*(((n+1:ℕ):ℝ)/L^3)*stiffness v L T (n+1) z ∧ Y ≤ 2*(((n+1:ℕ):ℝ)/L^3)*‖z‖^2 := by
  intro Δ
  obtain ⟨ρ₀,a,h₀,ha,h⟩ := twist hv hi he he'
  refine ⟨ρ₀,a/2,h₀,by positivity,?_⟩
  intro ρ T hρ hd hT ht
  obtain ⟨L₁,h₁⟩ := eventually_atTop.mp (h ρ T hρ hd hT ht)
  refine ⟨max 1 L₁,by positivity,?_⟩
  intro L n hL hn
  obtain ⟨hL₀,hL₁⟩ := max_le_iff.mp hL
  have hl := one_pos.trans_le hL₀
  have hu := h₁ L hL₁ n hn
  refine ⟨Gap.fraction_le_of_twist hv hl hT hu,by rwa [show 2*(a/2)=a by ring],?_⟩
  intro z Y
  have hs := response hv hl hT ha (window (deficit_range he he').2 hρ hl hn).2.2.1 hu z
  have hy := convention hv hl hT n z
  exact ⟨hs.1.trans_eq hy.symm,hy,hy.le.trans hs.2⟩

end Bulk.NearIdeal
