module

public import Bulk.QuartzPinned
public import Bulk.AgatePick

/-! # Quantitative lower bound in a fixed winding event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Agate
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow Bright Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}
variable {Y : Picks}

variable [NeZero X.N] [NeZero n] {W : Mix n j}

set_option maxHeartbeats 500000 in
theorem grid (E : Event) (h : Tuned Y b r δ c C)
    (hS : Sieve.Fine b Y.p) (hl : k ≠ 0) (hl' : 1 ≤ Y.p*2^k) (hm : 8*D ≤ δ*(ρ*X.s^3))
    (hr : 0 < r) (hr' : r ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hD : 0 < D) (hc : 4*c ≤ δ)
    (hθ : 0 ≤ θ) (ht : θ ≤ Iris.rate D δ) (ht' : θ ≤ Y.p/4)
    (hv : IsRepulsive X.v) (hρ : 0 < ρ) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) (hn : ρ*X.L^3/2 ≤ n)
    (hg : Good X B j) (hroom : Room X B) (hcharge : X.K * loss B X.r₀ ≤ δ*(32*r))
    (hk : b^k = X.N) (hrate : fraction X/8 = r) (hK : X.K = Y.K) (hM : X.M₁ = Y.M)
    (ha : X.α = Y.a/(ρ*X.s^3)) (hμ : Y.a ≤ ρ*X.s^3)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (Y.p/16) G (W G))
    (h2 : Iris.Tail X.v X.L T ρ D X.m n X.N J) (hf : Fair X ρ T c C θ n hj) :
    Quartz.wins E X.L (gridKernel (ι := Fin n) (energy X.v X.L X.m) X.h J)
      (Y.p/4*vol b k) (target δ n) := by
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
  have hsave := Iris.shortfall (q:=Y.p/16) hf hv.measurable hL hT hD hd (by linarith)
    (NeZero.pos _) hρ hg.side hn hm hθ ht h2 hν hα.le hα' (by rw [hK];exact h.cap) hcap hc
    (by linarith)
  have hfit : Fits X (setup Y b k δ r (n*X.α)) B j := by
    refine ⟨hg,hroom,hk,h.graph,h.price,?_,hd.le,by change δ ≤ 1;linarith,?_,?_⟩
    · rw [hM,hrate];exact h.tail
    · rw [hrate];exact hcharge
    · change 0 ≤ r*(n*X.α)
      positivity
  exact Quartz.on_grid E hfit hv hS hp hl hl' hd hd' hw hα hα' hT hj hh hflag
    (mul_nonneg (by linarith) (sq_nonneg _))
    (h.enough hr hr' hd hrate hK (mass_le hk hn ha hα.le hμ0)) hsave

end Bulk.Agate
