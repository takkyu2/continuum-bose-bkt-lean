module

public import Bulk.JunctionCover
public import Bulk.TurnPair

/-! # Identifying the integrated fraction with the physical tagged particle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Junction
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
variable {θ ζ y J W₀ : ℝ}


open BoseGas2D.Gas (orbit)
open RareArms

lemma trace (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : ℝ) :
    ENNReal.ofReal ((n+1:ℕ):ℝ) *
      Tide.trace hv hL hT (n:=n+1) (fun π _ => giant x π) =
    ENNReal.ofReal (boseMean v L T (n+1) (fun π _ => labels x π) *
      (partitionFunction v L T (n+1) 0).re) := by
  have ht := one_div_pos.mpr hT
  let M := Half.heat hv hL ht (n+1)
  have hp := isDominated_planeKernel (ι:=Fin (n+1)) hv.measurable L ht
  rw [Tag.mean_eq v L T (n:=n+1) (labels x),div_mul_cancel₀ _ (Tag.partition_pos hv hL hT _).ne',
    Tag.mass,← inv_factorial_mul_ofReal,ENNReal.ofReal_sum_of_nonneg fun π _ =>
      mul_nonneg (labels_nn x π) (Tag.weight_nonneg hp π)]
  have hm (π : Perm (Fin (n+1))) : Measurable (fun P => giant x π * M.1 P (P ∘ π)) :=
    (Half.line_meas M π).const_mul _
  unfold Tide.trace Lagoon.mean
  rw [lintegral_finsetSum _ (fun π _ => hm π),mul_left_comm,mul_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  change _ * (∫⁻ P, giant x π * Half.line M π P ∂confM (box L) (n+1)) = _
  rw [lintegral_const_mul _ (Half.line_meas M π),← mul_assoc,giant,← ENNReal.ofReal_mul
    (by positivity),mul_div_cancel₀ _ (by positivity),ENNReal.ofReal_mul (labels_nn x π)]
  exact congrArg (_ * ·) (Half.sector hv hL ht π)

lemma tag (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) {x c' : ℝ}
    (hx : c'*((n+1:ℕ):ℝ) ≤ x)
    (he : ENNReal.ofReal x * Surf.Z v L T (n+1) ≤
      ENNReal.ofReal ((n+1:ℕ):ℝ) * Tide.trace hv hL hT (n:=n+1) (fun π _ => giant x π)) :
    c' ≤ tagMean v L T n (fun j => if c'*(n+1) ≤ (j:ℝ) then 1 else 0) := by
  have hz := Tag.partition_pos hv hL hT (n+1)
  have ht := one_div_pos.mpr hT
  have hh : 0 ≤ boseMean v L T (n+1) (fun π _ => labels x π) := by
    rw [Tag.mean_eq]
    exact div_nonneg (Tag.mass_nonneg (isDominated_planeKernel hv.measurable L ht)
      (labels_nn x)) hz.le
  rw [trace hv hL hT,Surf.Z,mul_comm,← ENNReal.ofReal_mul hz.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hh hz.le)] at he
  rw [mul_comm _ x] at he
  have he' := le_of_mul_le_mul_right he hz
  let D := fun j : ℕ => if c'*((n+1:ℕ):ℝ) ≤ (j:ℝ) then (1:ℝ) else 0
  have hd (j : ℕ) : 0 ≤ D j := by unfold D;split <;> simp
  have hg := hx.trans (he'.trans (Tag.mono hv hL hT (G:=fun π => ∑ i, D (orbit π i).card)
    (by
      intro π
      refine sum_le_sum fun i _ => ?_
      unfold D
      split
      · rename_i he; rw [ite_eq_left (hx.trans he)]
      exact hd _)))
  rw [Tag.all_labels hv hL hT hd,mul_comm] at hg
  have hr := le_of_mul_le_mul_left hg (by positivity : 0 < ((n+1:ℕ):ℝ))
  simpa only [D,Nat.cast_add,Nat.cast_one] using hr

end Bulk.Junction
