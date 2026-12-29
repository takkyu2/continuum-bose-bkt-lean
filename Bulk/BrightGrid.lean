module

public import Bulk.BrightPay
public import Bulk.GlowUniform

/-! # The physical comparison on a complete block, including the sampling losses -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bright
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}


variable {Y : Picks}

lemma cells_volume (hk : b^k = X.N) : vol b k = (X.N:ℝ)^3 := by
  rw [vol,← hk,Nat.cast_pow,← pow_mul,← pow_mul,Nat.mul_comm]

lemma mass_le (hk : b^k = X.N) (hn : ρ*X.L^3/2 ≤ n) (ha : X.α = a/(ρ*X.s^3))
    (hα : 0 ≤ X.α) (hμ : 0 < ρ*X.s^3) : a*vol b k ≤ 2*(n*X.α) := by
  have h1 : X.α*(ρ*X.s^3) = a := (eq_div_iff hμ.ne').mp ha
  rw [cells_volume hk,← h1]
  unfold Par.L at hn
  linarith only [mul_le_mul_of_nonneg_right hn hα]

variable [NeZero X.N] [NeZero n] {W : Mix n j}

set_option maxHeartbeats 500000 in
theorem Tuned.grid (h : Tuned Y b r δ c C) (hr : 0 < r) (hr' : r ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hD : 0 < D) (hc : 4*c ≤ δ)
    (hθ : 0 ≤ θ) (ht : θ ≤ tolerance D δ) (ht' : θ ≤ Y.p/4)
    (hv : IsRepulsive X.v) (hρ : 0 < ρ) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) (hn : ρ*X.L^3/2 ≤ n)
    (hg : Good X B j) (hroom : Room X B) (hcharge : X.K * loss B X.r₀ ≤ δ*(32*r))
    (hk : b^k = X.N) (hrate : fraction X/8 = r) (hK : X.K = Y.K) (hM : X.M₁ = Y.M)
    (ha : X.α = Y.a/(ρ*X.s^3)) (hμ : Y.a ≤ ρ*X.s^3)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (Y.p/16) G (W G))
    (h2 : Second X.v X.L T ρ D X.m n X.N J) (hf : Fair X ρ T c C θ n hj) :
    Tag.z X.v X.L T X.m J (n:=n) (fun _ => target δ n) ≤ Tag.z X.v X.L T X.m J (n:=n) same := by
  have hL : 0 < X.L := by
    have := hg.side
    have := NeZero.pos X.N
    unfold Par.L
    positivity
  have hy := one_pos.trans_le h.apos
  have hμ0 := hy.trans_le hμ
  have hα : 0 < X.α := ha.symm ▸ div_pos hy hμ0
  have hα' : X.α ≤ 1 := ha.trans_le ((div_le_one hμ0).mpr hμ)
  have hν : X.ν/2 < 1 := by rw [hg.area];norm_num
  have hflag := hf.rare hv.measurable hL hν hθ ht' hy hμ ha
    (by rw [hK,hM]; exact h.mark)
  have hp := h.price_le
  have hcap : 2*(1+X.α*(C*(ρ*X.s^3))) ≤ X.K*δ := by
    rw [hK,mul_left_comm X.α,(eq_div_iff hμ0.ne').mp ha]
    exact h.room
  have hsave := hf.yield (q:=Y.p/16) hv hL hT hD hd (by linarith) (by linarith)
    hρ hg.side ht h2 hn hν hα.le hα' (by rw [hK];exact h.cap) hcap hc
  have hfit : Fits X (setup Y b k δ r (n*X.α)) B j := by
    refine ⟨hg,hroom,hk,h.graph,h.price,?_,hd.le,by change δ ≤ 1;linarith,?_,?_⟩
    · rw [hM,hrate];exact h.tail
    · rw [hrate];exact hcharge
    · change 0 ≤ r*(n*X.α)
      positivity
  exact hfit.bound hv h.payable (by change Y.p/16 ≤ 1;linarith) hw hα hα' hT hj hh le_rfl hflag
    (mul_nonneg (by linarith) (sq_nonneg _))
    (h.enough hr hr' hd hrate hK (mass_le hk hn ha hα.le hμ0)) hsave

end Bulk.Bright
