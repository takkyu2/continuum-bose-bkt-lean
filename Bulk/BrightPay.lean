module

public import Bulk.BrightPick

/-! # Balance the sampling diagonal against the graph and cell errors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bright
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}


variable {Y : Picks} {e t V : ℝ}

lemma diagonal (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < δ)
    (hx : 4 ≤ δ*r^2*a) (he : a ≤ 2*e) (h0 : 0 ≤ e) :
    e + r^2*e ≤ δ*(r*e)^2 := by
  have ht : 2 ≤ δ*r^2*e := by
    linarith only [hx,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ δ*r^2)]
  linarith only [mul_le_mul_of_nonneg_right ht h0,
    mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr' (n:=2)) h0]

lemma Tuned.errors (h : Tuned Y b r δ c C) (hr : 0 < r) (hd : 0 < δ)
    (hv : 1 ≤ V) (hx : Y.a*V ≤ 2*e) (ht : t ≤ Y.ε) :
    2*(r*e)*Y.K*((2*Y.ε+t)*V) + r*e*Y.K * (16*(b:ℝ)^6*Y.p*V) ≤ 2*δ*(r*e)^2 := by
  have h0 := one_pos.trans_le hv
  have ha := one_pos.trans_le h.apos
  have he : 0 < e := by linarith only [hx,mul_pos ha h0]
  have he' := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ δ*r)
  have h₁ : 2*Y.K*((2*Y.ε+t)*V) ≤ δ*(r*e) := by
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (Y.K:ℝ)*V),
      mul_le_mul_of_nonneg_right h.fine h0.le,he']
  have h₂ : Y.K*(16*(b:ℝ)^6*Y.p*V) ≤ δ*(r*e) := by
    linarith only [mul_le_mul_of_nonneg_right h.cheap h0.le,he']
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : 0 ≤ r*e)]

lemma Tuned.balance (h : Tuned Y b r δ c C) (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < δ)
    (hv : 1 ≤ V) (hx : Y.a*V ≤ 2*e) (ht : t ≤ Y.ε) :
    (1/2-11*δ)*(r*e)^2 + (e+r^2*e) +
      ((r*e)^2*(1/2+t) + 2*(r*e)*Y.K*((2*Y.ε+t)*V)) +
        r*e*Y.K * (16*(b:ℝ)^6*Y.p*V) ≤ r*e*((1-δ)*r) * ((1-6*δ)*e) := by
  have ha := one_pos.trans_le h.apos
  have h1 := (le_mul_of_one_le_right ha.le hv).trans hx
  have h2 := diagonal hr hr' hd h.diag h1 (by linarith)
  linarith only [h2,h.errors hr hd hv hx ht,
    mul_le_mul_of_nonneg_left (ht.trans h.small) (sq_nonneg (r*e)),sq_nonneg (δ*r*e)]

def setup (Y : Picks) (b k : ℕ) (δ r e : ℝ) : Setting := ⟨b,Y.m,k,Y.p,Y.ε,δ,r*e⟩

def target (δ : ℝ) (n : ℕ) := (1/2-11*δ)*(n:ℝ)^2

lemma Tuned.enough (h : Tuned Y b r δ c C) (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < δ)
    (hrate : fraction X/8 = r) (hk : X.K = Y.K)
    (hx : Y.a*vol b k ≤ 2*(n*X.α)) :
    Enough X (setup Y b k δ r (n*X.α)) n (target δ n) ((1-6*δ)*(n*X.α)) := by
  have hb : (1:ℝ) ≤ b := by
    exact_mod_cast (by decide : 1 ≤ 24).trans (Braid.calibrated h.graph).bpos
  have hv : 1 ≤ vol b k := one_le_pow₀ (one_le_pow₀ hb)
  have he := h.balance hr hr' hd hv hx (charge_le h.graph)
  simp only [Enough,Beacon.slope,target,Beacon.offset,Beacon.cost,Braid.tax,Beacon.factor,
    Beacon.discard,Beacon.gain,setup,hrate,hk]
  linarith only [he]

end Bulk.Bright
