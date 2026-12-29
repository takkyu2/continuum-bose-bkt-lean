module

public import Bulk.FoyerLower

/-! # Comparison of open and closed strings in a fixed exterior -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Foyer
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}
variable [NeZero g] {p₀ : ℝ}
open Atrium
variable {κ₀ : ℝ}


def sumCost (c d : ℝ≥0∞) (F R : Perm (Fin n) → Paths n j → ℝ≥0∞)
    (π : Perm (Fin n)) (P : Paths n j) := 2 * (c * F π P + d * R π P)

lemma sumCost_meas (c d : ℝ≥0∞) {F R : Perm (Fin n) → Paths n j → ℝ≥0∞} {π : Perm (Fin n)}
    (hf : Measurable (F π)) (hr : Measurable (R π)) : Measurable (sumCost c d F R π) :=
  measurable_const.mul ((measurable_const.mul hf).add (measurable_const.mul hr))

lemma add_inner (ha : a+1 = (k+1)*(j+1)) (L : ℝ) (W : Finset (Fin n))
    (Z : Paths (spare σ k G).card j) (X : G → Space) (u v : ℝ≥0∞)
    {F R : Perm (Fin n) → Paths n j → ℝ≥0∞} (hf : ∀ π, Measurable (F π))
    (hr : ∀ π, Measurable (R π)) :
    (∑ π, Side.inner ha L W G σ Z X (sumCost u v F R) π) =
      2 * (u * (∑ π, Side.inner ha L W G σ Z X F π) +
        v * ∑ π, Side.inner ha L W G σ Z X R π) := by
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  by_cases he : Aligned k W G σ π
  · have h₁ : Measurable (fun M => F π (fill ha he Z X M)) :=
      (hf π).comp (Side.fill_meas ..)
    have h₂ : Measurable (fun M => R π (fill ha he Z X M)) :=
      (hr π).comp (Side.fill_meas ..)
    simp only [Side.inner,dite_eq_left he,sumCost]
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,lintegral_add_left (h₁.const_mul u),
      lintegral_const_mul _ h₁,lintegral_const_mul _ h₂]
  simp [Side.inner,he]

lemma compare_outer {w c d z t x y l : ℝ≥0∞} (hx : w*x ≤ y) (hl : z*l ≤ 2*(c*x+d*t)) :
    (w*l)*z ≤ 2*(c*y+d*(w*t)) := by
  rw [mul_assoc,mul_comm l]
  refine (mul_le_mul_right hl w).trans ?_
  rw [mul_left_comm w 2,mul_add,mul_left_comm w c,mul_left_comm w d]
  exact mul_le_mul_right (add_le_add_left (mul_le_mul_right hx _) _) _

end Bulk.Foyer
