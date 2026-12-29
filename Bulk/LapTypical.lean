module

public import Bulk.LapMass
public import Bulk.LapThreshold
public import Bulk.PinnedPhysicalWind

/-! # A diverging number of labels on genuinely winding cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

open Classical Winding

theorem typical (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
      ∃ q : ℝ, 0 < q ∧ ∀ ε : ℝ, 0 < ε → ∃ a K : ℝ, 0 < a ∧ 1 ≤ K ∧
      ∀ (L : ℝ) (n : ℕ), K ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      1-ε ≤ Winding.prob v L T (carriers (n:=n+1) L q (L*(a*Real.sqrt (d*L/T)))) := by
  obtain ⟨d₀,_,C,_,_,_,hd₀,_,hC,_,_,_,h⟩ := fixed_low hv hi hA
  refine ⟨d₀,hd₀,fun d T hd hd' hT ht => ?_⟩
  obtain ⟨K,hK,h⟩ := h d T hd hd' hT ht
  let q := cutoff v d 1 T
  refine ⟨q,cutoff_pos v d one_pos hT, fun ε hε => ?_⟩
  obtain ⟨J,hJ⟩ := polynomial (factor_pos hT) (half_pos hε) 3
  let a := min 1 (ε/(54*C))
  have ha : 0 < a := by unfold a;positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  let R := max 1 (Real.sqrt (1/T))
  refine ⟨a,max R (max J (max K (T*(1/a)^2/d))),ha,(le_max_left _ _).trans
    (le_max_left _ _),fun L n hL hl hn => ?_⟩
  simp only [R,max_le_iff] at hL
  obtain ⟨⟨hl1,hls⟩,hj,hk,hw⟩ := hL
  have hl0 := one_pos.trans_le hl1
  have hh := h n L hk hl hn
  have hn' : ((n+1:ℕ):ℝ) ≤ 2*d*L^3 := by simpa using hn
  refine count_mass hv hl0 hT _ (by positivity) hε hC ha ha1 (min_le_right _ _)
    (wide hd hT ha ha1 hw).2 ?_ (fun w => ?_)
  · refine (fast hv hd one_pos hT (max_le hl1 hls) hn').trans ?_
    rw [one_mul,Real.exp_neg,← mul_assoc,mul_comm (L^3),← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    exact hJ L hl1 hj
  refine (hh.1 w).1.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

theorem limit_speed (hv : IsRepulsive v) (hρ : 0 < ρ) (hT : 0 < T) (hA : 0 < A) :
    ∃ q K : ℝ, 0 < q ∧ 1 ≤ K ∧ ∀ (L : ℝ) (n : ℕ), K ≤ L → (n+1:ℝ) ≤ 2*ρ*L^3 →
      Winding.prob v L T (running (n:=n+1) L q 0) ≤ Real.exp (-(A*L)) := by
  obtain ⟨K,h⟩ := simple (H:=A) (factor_pos hT)
  let D := A+1
  have hD : 0 < D := by unfold D;positivity
  refine ⟨cutoff v ρ D T, max (max 1 (Real.sqrt (1/T))) K, cutoff_pos v ρ hD hT,
    (le_max_left _ _).trans (le_max_left _ _),fun L n hL hn => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  exact (fast (n:=n) hv hρ hD hT h₁ (by simpa using hn)).trans (h L ((le_max_left _ _).trans h₁) h₂)

end Bulk.Lap
