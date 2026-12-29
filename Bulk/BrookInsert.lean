module

public import Bulk.BrookMixed
public import Bulk.BrookTangent

/-! # The insertion inequality against an arbitrary environment of old trajectories -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.LoopBounds

open Kernel Limit

structure Setup (v : Space → ℝ≥0∞) (L T s h : ℝ) (o : Space)
    (p r j k : ℕ) : Prop where
  valid : IsRepulsive v
  period : 0 < L
  temperature : 0 < T
  fit : Fit p s h
  cell : ball o (radius s) ⊆ Bulk.cell L
  range : ∀ z, radius s < ‖z‖ → v z = 0
  even : j+1 = 2*r
  phase : 2*(r:ℝ)*h = 1/T
  size : 0 < k
  long : 4*p ≤ k*r

def rate (s : ℝ) (v : Space → ℝ≥0∞) := G^2 * heat s 0 * strength v

def extra {S : Type} (E : S → S → ℝ) (Y : Fin n → S) (X : Fin k → S) :=
  ENNReal.ofReal (Real.exp (-(pairSum E X + mixed E Y X)))

theorem Setup.insert (w : Setup v L T s h o p r j k) (m : ℕ)
    (ha : 0 ≤ a) (ha' : 2⁻¹ * (k * (1/T * bill s T v k)) ≤ a)
    (Y : Fin n → Fin (j+1) → Space) :
    zed (path o s h) (k*r) * ENNReal.ofReal a ≤
      zed (path o s h) (k*r) * ((k:ℝ≥0∞) * ENNReal.ofReal h *
        ENNReal.ofReal (rate s v) * tally L s o Y) +
      ENNReal.ofReal (Real.exp (2*a)) *
        ∫⁻ X, loop h j k X * extra (legEnergy v L h m) Y X ∂law o s j k := by
  have he := mass o s h j w.size w.even
  have hf : (∫⁻ X, loop h j k X ∂law o s j k) ≠ ∞ := by
    rw [he]
    exact path_fin o s w.fit.step _ (by have := w.long;have := w.fit.steps;omega)
  have hs := w.fit.self_cost w.valid w.period w.cell w.temperature w.even w.phase m w.size w.long
  have hx := w.fit.cross_cost (k:=k) w.valid w.period w.cell w.range m w.even
    (by have := w.long;omega) Y
  have hE := measurable_legEnergy w.valid.measurable L h m j
  have h₀ := legEnergy_nonneg v L w.fit.step.le m (j:=j)
  have hg := linear_lower ha (loop_meas h j k) (BoseGas2D.Gas.measurable_pairSum hE)
    (mixed_meas hE Y k) (BoseGas2D.Gas.pairSum_nonneg h₀) hf
    (hs.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ha') _))
  rw [he] at hg
  exact hg.trans (add_le_add hx le_rfl)

end Bulk.Brook
