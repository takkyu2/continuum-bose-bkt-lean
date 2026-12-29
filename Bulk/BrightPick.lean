module

public import Bulk.GlowSampling
public import Bulk.BeaconBound

/-! # Quantitative choices before the density and box size are fixed -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bright
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}


def Base (b : ℕ) := 24 ≤ b ∧ ∀ ε : ℝ, 0 < ε → ∃ m, Net.Refined b m ε

theorem exists_base : ∃ b, Base b := by
  obtain ⟨b,J,a,p,q,K,h⟩ := Net.parameters
  exact ⟨b,h.budget.wide.size,fun _ he => Net.Panel.tune he h.budget.wide h.large⟩

lemma charge_le (hc : Net.Refined b m ε) : Net.Mosaic.charge m ≤ ε := by
  obtain ⟨J,a,p,q,K,h,rfl,he⟩ := hc
  have h1 : (2:ℝ)^J ≤ 2^(6*J) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : 1/(2*(32*(2:ℝ)^(6*J))) ≤ 261/2^J := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h1,pow_pos (show (0:ℝ)<2 by norm_num) (6*J)]
  unfold Net.Mosaic.charge
  push_cast
  linarith only [he,h.budget.ppos,h.budget.qpos,h2]

structure Picks where
  m : ℕ
  M : ℕ
  K : ℕ
  a : ℝ
  ε : ℝ
  p : ℝ

structure Tuned (Y : Picks) (b : ℕ) (r δ c C : ℝ) : Prop where
  graph : Net.Refined b Y.m Y.ε
  small : Y.ε ≤ δ
  fine : 12*Y.K*Y.ε ≤ δ*r*Y.a
  price : 0 < Y.p
  price_le : Y.p ≤ δ
  payable : (b:ℝ)^6*(2*Y.p) ≤ 1/2
  cheap : 32*Y.K*(b:ℝ)^6*Y.p ≤ δ*r*Y.a
  tail : Tail Y.m (4*Y.M) r Y.p
  mark : FlagProbability.MarkBound c C (Y.p/4) (121^3) (8*Y.M+1) Y.a Y.K
  apos : 1 ≤ Y.a
  diag : 4 ≤ δ*r^2*Y.a
  cap : (0:ℝ) < Y.K
  room : 2*(1+C*Y.a) ≤ Y.K*δ

theorem tune (hb : Base b) (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < δ) (hc : 0 < c) (hC : 0 < C) :
    ∃ Y, Tuned Y b r δ c C := by
  obtain ⟨F,hF,hs⟩ := sample hc hC hd
  let ε := min δ (δ*r/(12*F))
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨m,hm⟩ := hb.2 ε he
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr ((by decide : 0 < 24).trans_le hb.1)
  let p := min δ (min (1/(4*(b:ℝ)^6)) (δ*r/(32*F*(b:ℝ)^6)))
  have hp : 0 < p := by unfold p;positivity
  obtain ⟨M,_,ht⟩ := trials_exist m hr hr' hp
  obtain ⟨a,K,h1,h2,h3,h4,h5,h6⟩ := hs (8*M+1) (p/4) (4/(δ*r^2)) (by positivity)
  have ha := one_pos.trans_le h1
  refine ⟨⟨m,M,K,a,ε,p⟩,hm,min_le_left _ _,?_,hp,min_le_left _ _,?_,?_,ht,h6,h1,?_,h3,h5⟩
  · have hh : ε ≤ δ*r/(12*F) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hh
    change 12*K*ε ≤ δ*r*a
    linarith only [mul_le_mul_of_nonneg_right hh ha.le,mul_le_mul_of_nonneg_right h4 he.le]
  · have hh : p ≤ 1/(4*(b:ℝ)^6) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at hh
    change (b:ℝ)^6*(2*p) ≤ 1/2
    linarith
  · have hh : p ≤ δ*r/(32*F*(b:ℝ)^6) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at hh
    change 32*K*(b:ℝ)^6*p ≤ δ*r*a
    linarith only [mul_le_mul_of_nonneg_right hh ha.le,
      mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (b:ℝ)^6*p)]
  · exact (div_le_iff₀' (by positivity : 0 < δ*r^2)).mp h2

end Bulk.Bright
