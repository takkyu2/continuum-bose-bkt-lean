module

public import Bulk.GustTest
public import Bulk.ColdPhysical

/-! # Normalization by the physical stiffness, uniformly in direction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gust
open MeasureTheory Cut Bulk.Vector Half.Flux
open scoped ENNReal Nat

variable {n k : ℕ} {v : Space → ℝ≥0∞} {L T d t r A ε c η M δ : ℝ} {z : Space}

open PD

lemma factor (L T : ℝ) (z : Space) (v : Space → ℝ≥0∞) (F : Perm (Fin n) → ℝ) :
    mean v L T (tilt L T z (fun _ => F)) =
      rate L T n * boseMean v L T n (fun π u => projected z u^2 * F π) := by
  have h : (fun w π => tilt L T z (fun _ => F) w π) =
      (fun w π => rate L T n * (component z w^2 * F π)) := by
    funext w π
    rw [tilt,square,mul_assoc]
  rw [show tilt L T z (fun _ => F) = _ from h,Half.Flux.scale]
  simp only [mean,component_eq]

lemma constant (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T)
    (n : ℕ) (z : Space) (y : ℝ) :
    mean (n:=n) v L T (tilt L T z (fun _ _ => y)) = y * stiffness v L T n z := by
  have he : tilt (n:=n) L T z (fun _ _ => y) =
      (fun w π => y * tilt L T z (fun _ _ => 1) w π) := by
    funext w π
    rw [tilt,tilt,mul_one,mul_comm]
  rw [he,Half.Flux.scale,factor,stiffness_eq hv hl ht]
  simp only [mul_one,rate]

lemma divide {x y s b : ℝ} (he : 0 < ε) (hb : 0 < b) (hs : b ≤ s)
    (h : |x-y*s| ≤ ε*b) : |x/s-y| ≤ ε := by
  have hp := hb.trans_le hs
  apply le_of_mul_le_mul_right _ hp
  have heq : |x/s-y| * s = |x-y*s| := by
    calc
      _ = |x/s-y| * |s| := by rw [abs_of_pos hp]
      _ = _ := by rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hp.ne']
  rw [heq]
  exact h.trans (mul_le_mul_of_nonneg_left hs he.le)

theorem result {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ z : Space, ‖z‖ = 1 → 0 < stiffness v L T (n+1) z ∧
      ∀ F : (ℕ → ℝ) → ℝ, (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
      (∀ x y, Summable (fun i => |x i - y i|) → |F x - F y| ≤ ∑' i, |x i - y i|) →
      |L^2*T/(2*((n+1:ℕ):ℝ)) * boseMean v L T (n+1)
        (fun π u => projected z u ^ 2 * F (cycleFractions π)) / stiffness v L T (n+1) z -
        (∫ u, F (stickFractions u) ∂stickLaw)| ≤ ε := by
  obtain ⟨D,a,c,u,hD,ha,_,_,hh⟩ := Gap.fixed_boxes hv hi hA
  obtain ⟨K₀,_,h0⟩ := hh 1 one_pos
  obtain ⟨D',K,hD',hK,h⟩ := Gust.joint hv hi hA (mul_pos he (half_pos ha))
  refine ⟨min D D',max K K₀,by positivity,hK.trans (le_max_left _ _),
    fun d L T n hd hd' hl ht ha' hb hn hn' z hz => ?_⟩
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨hk,hk₀⟩ := max_le_iff.mp hb
  have h₁ := ((h0 d T hd hd₁ ht ha' L n hk₀ (by exact_mod_cast hn) (by exact_mod_cast hn')).2 z).1
  rw [hz,one_pow,mul_one] at h₁
  refine ⟨(half_pos ha).trans_le h₁,fun F hf hLip => ?_⟩
  have hTest : PD.Test F 1 := by
    refine ⟨zero_le_one,fun _ => hf _,?_⟩
    intro x y hx hy
    rw [one_mul]
    exact hLip x y (hx.diff hy)
  have hu := h d L T n hd hd₂ hl ht ha' hk hn hn' z hz (fun _ => F) (fun _ => hTest)
  rw [constant hv hl ht,factor] at hu
  simp_rw [cycle_eq]
  exact divide he (half_pos ha) h₁ hu

end Bulk.Gust
