module

public import Bulk.LobbyExpense

/-! # A fixed positive fraction of the particles occupy the zero mode -/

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


def fraction (κ₀ A J : ℝ) := (gain κ₀/4) / (Atrium.count*J*(20*A)^3)

lemma fraction_pos (hκ : 0 < κ₀) (ha : 0 < A) (hj : 0 < J) : 0 < fraction κ₀ A J := by
  have hc : 0 < Atrium.count := Road.packing_pos (by norm_num) zero_lt_one
  have h₁ := gain_pos hκ
  unfold fraction
  positivity

omit [NeZero g] in
lemma bound (hG : Dial.Grid g L (A/√d) P) (hd : 0 < d)
    (hκ : 0 < κ₀) (ha : 0 < A) (hj : 0 < J)
    (hn : (n:ℝ) ≤ d*L^3)
    (he : gain κ₀/4 * (g:ℝ)^3 ≤ Atrium.count * (J*√d) * M) :
    fraction κ₀ A J * n ≤ M := by
  have hc : 0 < Atrium.count := Road.packing_pos (by norm_num) zero_lt_one
  have hg := gain_pos hκ
  have hs := Real.sqrt_pos.mpr hd
  have hh : (n:ℝ)*√d ≤ (20*A)^3 * (g:ℝ)^3 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (hn.trans (mul_le_mul_of_nonneg_left (volume_le hG) hd.le)) hs.le) ?_
    exact le_of_eq (by field_simp;rw [Real.sq_sqrt hd.le])
  unfold fraction
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hs
  linarith only [mul_le_mul_of_nonneg_left hh hg.le,
    mul_le_mul_of_nonneg_left he (show 0 ≤ (20*A)^3 by positivity)]

end Bulk.Lobby
