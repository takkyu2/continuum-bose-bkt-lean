module

public import Bulk.RotorNarrow
public import Bulk.PackingPhysical

/-! # Gaussian lower bounds uniform in both density and temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open Gap RelayShift

theorem fixed_gaussian {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a c C : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < c ∧ 0 < C ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let B := d*L/T
      ∀ r : ℝ, 0 ≤ r → r ≤ a*B → ∀ w : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ r) →
        c * Real.exp (-(C*r^2/B)) / (Real.sqrt B)^3 ≤
          windProb v L T (n+1) w := by
  obtain ⟨ω,R,hv'⟩ := Dense.portion hv hi
  let I := strength v
  have hI : 0 < I := hi
  have hr : 0 < R/I := div_pos hv'.radius hI
  obtain ⟨M,hM,hm⟩ := hv.bounded
  obtain ⟨D,a,hD,ha,hcyc⟩ := narrow_point (div_pos hA hI) hr hv'.fraction (by positivity : 0 < M*I^2)
  obtain ⟨d₀,hd₀,hs⟩ := narrow_physical hv' D (one_pos.trans_le hD)
  refine ⟨d₀,a/4,fraction a (width 1 1),12/a,hd₀,by positivity,fraction_pos _ _,by positivity,
    fun d T hd hd₀' hT hT' => ?_⟩
  let b := √(I*d)
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = I*d := Real.sq_sqrt (by positivity)
  let ρ := d/b^3
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨hρ₀,_,hnar⟩ := hs d hd hd₀'
  have ht : 0 < T/b^2 ∧ T/b^2 ≤ A/I := by
    refine ⟨by positivity,?_⟩
    rw [he,div_le_div_iff₀ (by positivity) hI]
    linarith only [mul_le_mul_of_nonneg_left hT' hI.le]
  obtain ⟨L₂,_,h₂⟩ := hcyc ρ hρ₀ _ hnar (height hm hb he) _ ht
  refine ⟨max 1 (L₂/b),le_max_left _ _,fun L n hL hn hn' r _ hr' w hw => ?_⟩
  obtain ⟨hL₁',hL₂'⟩ := max_le_iff.mp hL
  have hL0 := one_pos.trans_le hL₁'
  have hn₁ : ρ*(b*L)^3 = d*L^3 := by unfold ρ;field_simp
  have hlow : ρ*(b*L)^3/2 ≤ n+1 := by rwa [hn₁]
  have hupp : (n+1:ℝ) ≤ 2*ρ*(b*L)^3 := by rwa [mul_assoc,hn₁,← mul_assoc]
  have hx := Normal.scaled_legal hv hb
  have heq : windProb (Normal.scaled v b) (b*L) (T/b^2) (n+1) w =
      windProb v L T (n+1) w := Dilate.average hb hv hx (Normal.scaled_law hb v) hL0 hT (n+1) _
  have hb' := (div_le_iff₀' hb).mp hL₂'
  have hh := h₂ (b*L) n hb' hlow hupp r
  rw [show ρ*(b*L)/(T/b^2)=d*L/T by unfold ρ;field_simp] at hh
  change r ≤ a/4*(d*L/T) at hr'
  rw [← heq]
  exact hh (by linarith) w hw

end Bulk.Roll
