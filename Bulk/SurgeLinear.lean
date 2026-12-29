module

public import Bulk.SurgeFixed
public import Bulk.ShiftCycles

/-! # Every winding up to a fixed fraction of the rescaled side supports macroscopic cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical
open scoped ENNReal

lemma absorption {X D H a c C : ℝ} (hD : 0 < D) (hc : 0 < c) (hC : 0 < C) (hH : 0 ≤ H)
    (hX : 1 ≤ X) (h : ((2/c+C*H+3+C*a^2)/D)^22 ≤ X) :
    2 * Real.exp (-(D * X^(23/22:ℝ))) ≤
      c * Real.exp (-(C*(H+(a*X)^2/X))) / (Real.sqrt X)^3 := by
  have hx := one_pos.trans_le hX
  have hg := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/22)
  rw [← Real.rpow_natCast_mul (by positivity),
    show ((22:ℕ):ℝ)*(1/22) = 1 by norm_num,Real.rpow_one,div_le_iff₀ hD] at hg
  have hk : 2/c + 3*X + C*(H + (a*X)^2/X) ≤ D*X^(23/22:ℝ) := by
    rw [show 23/22 = (1/22:ℝ) + 1 by norm_num,Real.rpow_add hx,Real.rpow_one,
      show (a*X)^2/X = a^2*X by field_simp]
    linarith only [mul_le_mul_of_nonneg_right hg hx.le,
      le_mul_of_one_le_right (by positivity : 0 ≤ 2/c+C*H) hX]
  have h1 : 2/c ≤ Real.exp (2/c) := by linarith [Real.add_one_le_exp (2/c)]
  have h2 : Real.sqrt X ≤ Real.exp X := by
    have hv : Real.sqrt X ≤ X := by
      apply le_of_sq_le_sq _ hx.le
      rw [Real.sq_sqrt hx.le];nlinarith
    linarith [Real.add_one_le_exp X]
  have h3 := mul_le_mul h1 (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 3) (by positivity)
    (Real.exp_pos _).le
  rw [← Real.exp_nat_mul,← Real.exp_add] at h3
  have h4 := (mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(D * X^(23/22:ℝ)))).le)
  rw [← Real.exp_add] at h4
  have h5 := h4.trans (Real.exp_le_exp.mpr
    (show 2/c + ((3:ℕ):ℝ)*X + -(D*X^(23/22:ℝ)) ≤ -(C*(H+(a*X)^2/X)) by
      push_cast;linarith))
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left h5 hc.le)

theorem fixed_linear {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ d₀ u a : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < a ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let X := Real.sqrt (strength v*d)*L
      ∀ w : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ a*X) →
        sectorCycles v L T n {w} u := by
  obtain ⟨d₁,u,D,hd₁,hu,hD,hE⟩ := fixed_rare hv hi hA
  obtain ⟨d₂,a,c,C,hd₂,ha,hc,hC,hW⟩ := RelayShift.fixed_points hv hi hA
  refine ⟨min d₁ d₂,u,a,by positivity,hu,ha,fun d T hd hd' hT ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hd'
  obtain ⟨L₁,hL₁,hA⟩ := hE d T hd h₁ hT ht
  obtain ⟨L₂,_,hB⟩ := hW d T hd h₂ hT ht
  let b := Real.sqrt (strength v*d)
  let H := 1+d/(b*T)
  have hb : 0 < b := by unfold b;positivity
  refine ⟨max (max L₁ L₂) (max 1 (((2/c+C*H+3+C*a^2)/D)^22)/b),
    hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)),fun L n hL hl hn w hw => ?_⟩
  obtain ⟨hf,hx⟩ := max_le_iff.mp hL
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hf
  obtain ⟨hX,hdX⟩ := max_le_iff.mp ((div_le_iff₀' hb).mp hx)
  refine hA L n hl₁ hl hn {w} ?_
  rw [one_sector]
  refine (absorption hD hc hC (show 0 ≤ H by unfold H;positivity) hX hdX).trans ?_
  exact hB L n hl₂ hl hn (a*(b*L)) (mul_nonneg ha.le (zero_le_one.trans hX)) le_rfl w hw

end Bulk.Pinned
