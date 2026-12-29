module

public import Bulk.IrisRate

/-! # At least the target mark yield away from overcrowded bad sets -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Iris
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Glow
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}


variable [NeZero X.N] {P Q : Arms n j} {E : Place n}

def face (α δ : ℝ) (n : ℕ) := (1-5*δ)*(n*α)

lemma high (hL : 0 < X.L) (hν : X.ν/2 < 1) (ha : 0 ≤ X.α) (hb : X.α ≤ 1)
    (hK : (0:ℝ) < X.K) (hδ : 2*(1+X.α*(C*(ρ*X.s^3))) ≤ X.K*δ)
    (hd : δ ≤ 1/6) (hρ : 0 ≤ ρ) (hs : 0 < X.s) (hd0 : 0 ≤ δ) (hc : 4*c ≤ δ)
    (hq : 2*q ≤ δ) (hn : ρ*X.s^3*(X.N:ℝ)^3/2 ≤ n)
    (hw : ∑ x, waste X ρ c C P Q E x ≤ δ*n) :
    ENNReal.ofReal (face X.α δ n) ≤ mean X q P Q E := by
  have ht : δ ≤ 1 := by linarith
  have h1 := saved hL hν ha hb hK hδ ht hρ hs hd0 hc P Q E
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    show (Fintype.card (Cell X.N):ℝ) = X.N^3 by simp [Cell,ZMod.card]] at h1
  have hu : (X.N:ℝ)^3 * (δ*(ρ*X.s^3)) + ∑ x, waste X ρ c C P Q E x ≤ 3*δ*n := by
    linarith only [hw,mul_le_mul_of_nonneg_left hn hd0]
  have h2 : (1-δ)*(1-3*δ)*(n*X.α) ≤ ∑ i, score X P Q E i := by
    linarith only [h1,mul_le_mul_of_nonneg_left hu (mul_nonneg (sub_nonneg.mpr ht) ha)]
  have h3 : 1-δ ≤ (1-q)^2 := by nlinarith [sq_nonneg q]
  have h4 : 1-2*δ ≤ (1-q)^2 * (1-δ) := by
    nlinarith only [mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr ht),sq_nonneg δ]
  have h5 : 1-5*δ ≤ (1-q)^2 * (1-δ)*(1-3*δ) := by
    nlinarith only [mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 1-3*δ),sq_nonneg δ]
  rw [mean_eq ha hb,retain,← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold face
  linarith only [mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ n*X.α),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (1-q))]

def low (X : Par) (q δ : ℝ) (P Q : Arms n j) (E : Place n) : ℝ≥0∞ :=
  if mean X q P Q E < ENNReal.ofReal (face X.α δ n) then 1 else 0

omit [NeZero X.N] in
lemma low_meas (hv : Measurable X.v) (q δ : ℝ) :
    Measurable fun x : Arms n j × Arms n j × Place n => low X q δ x.1 x.2.1 x.2.2 := by
  have hm : Measurable fun x : Arms n j × Arms n j × Place n => mean X q x.1 x.2.1 x.2.2 :=
    mean_meas hv q measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const

end Bulk.Iris
