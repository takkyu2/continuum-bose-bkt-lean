module

public import Bulk.BrookAlong
public import Bulk.BrookCross

/-! # Dependence of the loop cost on occupation of the enlarged ball -/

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
variable (f : Fit p s h)
include f

open Lagoon Finset

def tally (L s : ℝ) (o : Space) (Y : Fin n → Fin (j+1) → Space) :=
  ∑ a, ∑ i, disk L (2*radius s) o (Y a i)

def mixed {S : Type} (E : S → S → ℝ) (Y : Fin n → S) (X : Fin k → S) :=
  ∑ a, ∑ b, E (X a) (Y b)

omit f in
lemma mixed_meas {S : Type} [MeasurableSpace S] {E : S → S → ℝ}
    (hE : Measurable (Function.uncurry E)) (Y : Fin n → S) (k : ℕ) :
    Measurable (mixed E Y (k:=k)) :=
  Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    hE.comp (f:=fun w : Fin k → S => (w a,Y b)) ((measurable_pi_apply a).prodMk measurable_const)

omit f in
lemma mixed_eq {S : Type} [MeasurableSpace S] {E : S → S → ℝ}
    {ν : Measure (Fin k → S)} {D : (Fin k → S) → ℝ≥0∞}
    (hD : Measurable D) (hE : Measurable (Function.uncurry E)) (h₀ : ∀ x y, 0 ≤ E x y)
    (Y : Fin n → S) :
    (∫⁻ w, D w * ENNReal.ofReal (mixed E Y w) ∂ν) =
      ∑ a, ∑ b, ∫⁻ w, D w * ENNReal.ofReal (E (w a) (Y b)) ∂ν := by
  have hm (a : Fin k) (b : Fin n) : Measurable fun w => D w *
      ENNReal.ofReal (E (w a) (Y b)) := hD.mul
    (hE.comp (f:=fun w : Fin k → S => (w a,Y b))
      ((measurable_pi_apply a).prodMk measurable_const)).ennreal_ofReal
  have h1 (w : Fin k → S) : ENNReal.ofReal (mixed E Y w) =
      ∑ a, ∑ b, ENNReal.ofReal (E (w a) (Y b)) := by
    rw [mixed,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => h₀ _ _)]
    exact sum_congr rfl fun _ _ => ENNReal.ofReal_sum_of_nonneg (fun _ _ => h₀ _ _)
  simp_rw [h1,mul_sum]
  rw [lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun b _ => hm a b]
  exact sum_congr rfl fun a _ => lintegral_finsetSum _ fun b _ => hm a b

lemma Fit.cross_cost (hv : IsRepulsive v) (hL : 0 < L) (hc : ball o (radius s) ⊆ cell L)
    (hr : ∀ z, radius s < ‖z‖ → v z = 0) (m : ℕ)
    (he : j+1 = 2*r) (hn : 2*p ≤ k*r) (Y : Fin n → Fin (j+1) → Space) :
    (∫⁻ w, loop h j k w * ENNReal.ofReal (mixed (legEnergy v L h m) Y w) ∂law o s j k) ≤
      zed (path o s h) (k*r) * ((k:ℝ≥0∞) * ENNReal.ofReal h *
        ENNReal.ofReal (G^2 * heat s 0 * strength v) * tally L s o Y) := by
  have hD := loop_meas h j k
  rw [mixed_eq hD (measurable_legEnergy hv.measurable L _ m j)
    (legEnergy_nonneg v L f.step.le m)]
  let Z := zed (path o s h) (k*r)
  let U := ENNReal.ofReal (G^2 * heat s 0 * strength v)
  refine (sum_le_sum (g:=fun _ => ∑ b, ∑ i, ENNReal.ofReal h *
    (Z * (U * disk L (2*radius s) o (Y b i)))) fun a _ => ?_).trans_eq ?_
  · refine sum_le_sum fun b _ =>
      (along (L:=L) (ν:=law o s j k) (Q:=fun _ => Y b) hv f.step m hD
        (measurable_pi_apply a) measurable_const).trans ?_
    exact sum_le_sum fun i _ => mul_le_mul_right (f.cross hv hL hc hr he hn a i (Y b i)) _
  simp only [tally,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Z,U]
  ring

end Bulk.Brook
