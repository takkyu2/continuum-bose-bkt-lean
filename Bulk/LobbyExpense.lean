module

public import Bulk.LobbyBalance

/-! # Absorbing the excluded volume with constants independent of the box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lobby
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
open Dial Gauge
variable {P₀ : ℝ} {J₀ : Walk.Risk n j} {W₁ : Finset (Vertex g)}
open BoseGas2D.Gas.Phase (loss rate)
variable {γ : ℝ} {i₀ : Fin 3}
variable {κ₀ : ℝ}
open Foyer
variable {g₀ : ℕ} {d₀ : ℝ}


def gain (κ₀ : ℝ) := κ₀^2 * Spread.vol 1 / (8 * 20^3)

lemma gain_pos (h : 0 < κ₀) : 0 < gain κ₀ := by
  have ht := Spread.vol_pos zero_lt_one
  unfold gain
  positivity

omit [NeZero g] in
lemma volume_le (hG : Dial.Grid g L B P) : L^3 ≤ (20*B)^3 * (g:ℝ)^3 := by
  have hp := hG.pos
  have hL : 0 < L := by linarith [hG.large]
  rw [← mul_pow]
  refine pow_le_pow_left₀ hL.le ?_ _
  rw [← hG.fits]
  exact mul_le_mul_of_nonneg_right (by linarith [hG.hi]) (by positivity)

lemma raw (hG : Dial.Grid g L B P) (κ₀ : ℝ) :
    gain κ₀ * L^3 * (g:ℝ)^3 ≤ ((g:ℝ)^3 * (((g:ℝ)^3-1) * (κ₀^2/4))) *
      (B^3 * Spread.vol 1) := by
  have hp := hG.pos
  have hh := Spread.vol_pos zero_lt_one
  have hg : 2 ≤ (g:ℝ) := by
    by_contra! he
    nlinarith only [hG.large,hG.fits,mul_lt_mul_of_pos_right he (hp.trans_le hG.lo),hG.hi,hp]
  have hx : (g:ℝ)^3/2 ≤ (g:ℝ)^3-1 := by
    linarith [pow_le_pow_left₀ (by norm_num) hg 3]
  unfold gain
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (volume_le hG) (by positivity)) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)) (by positivity))
  exact le_of_eq (by ring)

lemma expense {N t : ℝ} (hb : 0 < b) (hH : 0 < H) (ht : 0 < t) (hL : 0 < L)
    (hn : N ≤ d*L^3) (ht' : t*d ≤ 1) (he : d*b^3 = ζ)
    (hd : 0 < d) (hx : 64*ζ + H⁻¹ ≤ gain κ₀/4) :
    N * (64*(b/3)^3) + H⁻¹ * (N*t) ≤ gain κ₀/4 * L^3 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (by positivity))
  rw [add_mul,← he]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · refine le_trans (mul_le_mul_of_nonneg_right hn (by positivity)) ?_
    nlinarith only [show 0 ≤ b^3*d*L^3 by positivity]
  refine le_trans (mul_le_mul_of_nonneg_right hn ht.le) ?_
  nlinarith only [mul_le_mul_of_nonneg_right ht' (pow_pos hL 3).le]

lemma net (hG : Dial.Grid g L B P) (hT : 0 < T) (hd : 0 < d)
    (hb : 0 < b) (hH : 0 < H) (hn : (n:ℝ) ≤ d*L^3)
    (ht : ((k+1:ℕ):ℝ)*(1/T)*d ≤ 1) (he : d*b^3 = ζ) (hx : 64*ζ + H⁻¹ ≤ gain κ₀/4)
    (hh : Balance g n κ₀ B T L α H b M k) :
    gain κ₀/4 * (g:ℝ)^3 ≤ Atrium.count * α * M := by
  have hL : 0 < L := by linarith [hG.pos,hG.large]
  have he' := expense hb hH (by positivity) hL hn ht he hd hx
  have hu := (raw hG κ₀).trans hh
  apply le_of_mul_le_mul_right _ (pow_pos hL 3)
  linarith only [hu,mul_le_mul_of_nonneg_right he' (pow_pos (Nat.cast_pos.mpr (NeZero.pos g) : (0:ℝ)<g) 3).le]

end Bulk.Lobby
