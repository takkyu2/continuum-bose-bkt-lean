module

public import Bulk.BrightPick
public import Bulk.PinnedBound
public import Bulk.SievePrice

/-! # Choosing a flag rate small enough for the multiscale estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Agate
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow Bright Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}

theorem choose_marks (hb : Base b) (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < δ) (hc : 0 < c) (hC : 0 < C) :
    ∃ Y, Tuned Y b r δ c C ∧ Sieve.Fine b Y.p := by
  obtain ⟨F,hF,hs⟩ := sample hc hC hd
  let ε := min δ (δ*r/(12*F))
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨m,hm⟩ := hb.2 ε he
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr ((by decide : 0 < 24).trans_le hb.1)
  let p₀ := min δ (min (1/(4*(b:ℝ)^6)) (δ*r/(32*F*(b:ℝ)^6)))
  let p := min p₀ (min 1 (1/(16*(b:ℝ)^6*b^96)))
  have hp : 0 < p := by unfold p p₀;positivity
  obtain ⟨M,_,ht⟩ := trials_exist m hr hr' hp
  obtain ⟨a,K,h1,h2,h3,h4,h5,h6⟩ := hs (8*M+1) (p/4) (4/(δ*r^2)) (by positivity)
  have ha := one_pos.trans_le h1
  refine ⟨⟨m,M,K,a,ε,p⟩,⟨hm,min_le_left _ _,?_,hp,(min_le_left _ _).trans (min_le_left _ _),?_,?_,ht,h6,h1,?_,h3,h5⟩,?_⟩
  · have hh : ε ≤ δ*r/(12*F) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hh
    change 12*K*ε ≤ δ*r*a
    linarith only [mul_le_mul_of_nonneg_right hh ha.le,mul_le_mul_of_nonneg_right h4 he.le]
  · have hh : p ≤ 1/(4*(b:ℝ)^6) :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at hh
    change (b:ℝ)^6*(2*p) ≤ 1/2
    linarith
  · have hh : p ≤ δ*r/(32*F*(b:ℝ)^6) :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at hh
    change 32*K*(b:ℝ)^6*p ≤ δ*r*a
    linarith only [mul_le_mul_of_nonneg_right hh ha.le,
      mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (b:ℝ)^6*p)]
  · exact (div_le_iff₀' (by positivity : 0 < δ*r^2)).mp h2
  · have ht : p ≤ 1/(16*(b:ℝ)^6*b^96) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at ht
    exact ⟨hp.le,(min_le_right _ _).trans (min_le_left _ _),by
      change (b:ℝ)^6 * (2 * p) * b^96 ≤ 1/8
      linarith only [ht]⟩

end Bulk.Agate
