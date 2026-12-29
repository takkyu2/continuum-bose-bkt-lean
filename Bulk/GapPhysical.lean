module

public import Bulk.GapOrder
public import Bulk.GapRigid
public import Bulk.DilateOrder
public import Bulk.DilateTorque

/-! # A single fixed potential at every positive temperature up to A times density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory
open scoped ENNReal

lemma fraction_le_of_twist {v : Space → ℝ≥0∞} (hv : IsRepulsive v)
    {d L T a : ℝ} {n : ℕ} (hL : 0 < L) (hT : 0 < T)
    (h : twistBounds v d L T n a) :
    a/2 ≤ superfluidFraction v L T (n+1) := by
  rw [Dilate.first hv hL hT]
  have h1 := (h (WithLp.toLp 2 ![1,0,0])).1
  norm_num [Unfold.norm_sq_plane] at h1
  exact h1

theorem fixed_order {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a c : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < c ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      0 < (partitionFunction v L T (n+1) 0).re ∧
      a*Real.sqrt d/2 ≤ superfluidFraction v L T (n+1) ∧
      twistBounds v d L T n (a*Real.sqrt d) ∧
      (∀ x y, (densityMatrix v L T n x y).im = 0 ∧ c*d ≤ (densityMatrix v L T n x y).re ∧
        (densityMatrix v L T n x y).re ≤ (n+1:ℝ)/L^3) ∧
      c/2*(n+1:ℝ) ≤ spatialMoment v L T n 0 ∧ spatialMoment v L T n 0 ≤ n+1 := by
  obtain ⟨ω,R,hv'⟩ := Dense.portion hv hi
  let I := strength v
  have hI : 0 < I := hi
  have hr : 0 < R/I := div_pos hv'.radius hI
  obtain ⟨D₁,c,L₁,h₁,hc,hL₁,hord⟩ := order (A/I) hr hv'.fraction
  obtain ⟨D₂,a,h₂,ha,htw⟩ := Vector.narrow_rigid (A/I) hr hv'.fraction
  obtain ⟨d₀,hd₀,hs⟩ := narrow_physical hv' (max D₁ D₂)
    (lt_max_of_lt_left (one_pos.trans_le h₁))
  refine ⟨d₀,a*√I*I,c,hd₀,by positivity,hc,fun d T hd hd' hT hT' => ?_⟩
  let b := √(I*d)
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = I*d := Real.sq_sqrt (by positivity)
  let ρ := d/b^3
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨hρ₀,_,hnar⟩ := hs d hd hd'
  have ht : 0 < T/b^2 ∧ T/b^2 ≤ A/I := by
    refine ⟨by positivity,?_⟩
    rw [he,div_le_div_iff₀ (by positivity) hI]
    linarith only [mul_le_mul_of_nonneg_left hT' hI.le]
  have h₁ := hord ρ ((le_max_left _ _).trans hρ₀) _ hnar _ ht
  obtain ⟨L₂,hL₂,h₂⟩ := htw ρ ((le_max_right _ _).trans hρ₀) _ hnar _ ht
  refine ⟨max L₁ L₂/b,div_pos (lt_max_of_lt_right hL₂) hb,fun L n hL hn hn' => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le (div_pos (lt_max_of_lt_right hL₂) hb) hL
  obtain ⟨hL₁',hL₂'⟩ := max_le_iff.mp ((div_le_iff₀' hb).mp hL)
  have hn₁ : ρ*(b*L)^3 = d*L^3 := by unfold ρ;field_simp
  have hlow : ρ*(b*L)^3/2 ≤ n+1 := by rwa [hn₁]
  have hupp : (n+1:ℝ) ≤ 2*ρ*(b*L)^3 := by rwa [mul_assoc,hn₁,← mul_assoc]
  have hx := Normal.scaled_legal hv hb
  have hγ := h₁ n _ hL₁' hlow hupp
  have hlow' := Dilate.lower_matrix hb hv hx (Normal.scaled_law hb v) hL0 hT (n:=n) (ρ:=d)
    (d:=c) (fun x y => (hγ x y).2)
  have htw' := Dilate.rigidity hb hv hx (Normal.scaled_law hb v) hL0 hT (ρ:=d)
    (h₂ n _ hL₂' hlow hupp)
  have hcst : a/ρ = a*√I*I*√d := by
    rw [show a*√I*I*√d=a*b*I by unfold b; rw [Real.sqrt_mul hI.le];ring]
    unfold ρ
    field_simp
    exact he.trans (mul_comm I d)
  rw [hcst] at htw'
  refine ⟨Tag.partition_pos hv hL0 hT _,fraction_le_of_twist hv hL0 hT htw',htw',
    fun x y => ⟨(Kernel.density_bounds hv hL0 hT n x y).1,hlow' x y,
      (Kernel.density_bounds hv hL0 hT n x y).2.2⟩,?_,mode_upper hv hL0 hT n⟩
  refine le_trans ?_ (mode_lower hv hL0 hT n _ (hlow' 0))
  linarith [mul_le_mul_of_nonneg_left hn' hc.le]

end Bulk.Gap
