module

public import Bulk.GlowBudget

/-! # Almost all independently marked legs are available in expectation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Glow
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D : ℝ}


lemma share_fin (X : Par) (q δ : ℝ) : share X q δ ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma discount (_hδ : 0 ≤ δ) (hd : δ ≤ 1/6) (hq : 2*q ≤ δ) :
    (1-6*δ) ≤ (1-q)^2*(1-δ)*(1-4*δ) := by
  have h1 : 1-δ ≤ (1-q)^2 := by nlinarith [sq_nonneg q]
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1-δ)
  have h3 : 1-2*δ ≤ (1-q)^2*(1-δ) := by nlinarith only [h2,sq_nonneg δ]
  nlinarith only [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 1-4*δ), sq_nonneg δ]

lemma share_le (hδ : 0 ≤ δ) (hd : δ ≤ 1/6) (hq : 2*q ≤ δ) (ha : 0 ≤ X.α) (n : ℕ) :
    ENNReal.ofReal ((1-6*δ)*(n*X.α)) + share X q δ * ENNReal.ofReal (4*δ*n) ≤
      share X q δ * n := by
  have h1 : 0 ≤ (1-q)^2 * ((1-δ)*X.α) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) ha)
  unfold share retain
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul h1,
    ← ENNReal.ofReal_mul h1,← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity))
      (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right (discount hδ hd hq)
    (show 0 ≤ n*X.α by positivity)]

variable [NeZero X.N] {hj : 2*(j+1) ≤ J}

theorem Fair.yield (h : Fair X ρ T c C θ n hj) (hv : IsRepulsive X.v) (hL : 0 < X.L) (hT : 0 < T)
    (hD : 0 < D) (hδ : 0 < δ) (hd : δ ≤ 1/6) (hq : 2*q ≤ δ)
    (hρ : 0 < ρ) (hs : 0 < X.s) (ht : θ ≤ tolerance D δ)
    (h2 : Second X.v X.L T ρ D X.m n X.N J) (hn : ρ*X.L^3/2 ≤ n)
    (hν : X.ν/2 < 1) (ha : 0 ≤ X.α) (hb : X.α ≤ 1)
    (hK : (0:ℝ) < X.K) (hcap : 2*(1+X.α*(C*(ρ*X.s^3))) ≤ X.K*δ) (hc : 4*c ≤ δ) :
    ENNReal.ofReal ((1-6*δ)*(n*X.α)) ≤ Yield X n j J T q hj := by
  have h3 := h.bills hv hL hT hD hδ (by positivity) ht h2 hn
  have h4 := CountBound.gridMean_mono (v:=X.v) (L:=X.L) (T:=T) (m:=X.m) fun w : Legs n J =>
    pointwise hL hν ha hb hK hcap (by linarith) hρ.le hs hδ.le hc q
      (firsts hj w) (seconds hj w) (ends hj w)
  obtain ⟨hP,hQ,hB⟩ := parts n hj
  rw [constant hv hL hT _ _ _ (ENNReal.mul_ne_top (share_fin X q δ) (ENNReal.natCast_ne_top _)),
    CountBound.gridMean_add hv.measurable hL hT (mean_meas hv.measurable q hP hQ hB),
    CountBound.gridMean_const_mul (share_fin X q δ)] at h4
  apply (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top (share_fin X q δ) (ENNReal.ofReal_ne_top (r:=4*δ*n)))).mp
  exact (share_le hδ.le hd hq ha n).trans (h4.trans (add_le_add le_rfl (mul_le_mul_right h3 _)))

end Bulk.Glow
