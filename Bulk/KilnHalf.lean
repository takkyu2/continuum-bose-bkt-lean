module

public import Bulk.KilnReject

/-! # Keeping half the insertion mass -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Kiln
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Cabin
variable {q M ξ : ℝ} {U₁ U₂ : Finset Space}
variable {F : Plan ha v C R L h r s A H b M D ε ξ q}


lemma divide (hv : Measurable v) (ha : a+1 = (k+1)*(j+1)) (L h r ε : ℝ) (l : ℕ)
    (E : Paths m j) (U₁ U₂ : Finset Space) (x y : Space) :
    value ha v L h r ε l E U₁ U₂ x y + missed ha v L h r ε l E U₁ U₂ x y =
      lump ha v L h r l E x y := by
  rw [value,missed,← lintegral_add_left (meas hv ..)]
  refine lintegral_congr fun P => ?_
  unfold weight weighted clean dirt
  split <;> simp

lemma split_half (he : U + V = K) (hk : K ≠ ∞)
    (hv : V ≤ ENNReal.ofReal (1/2) * K) :
    ENNReal.ofReal (1/2) * K ≤ U := by
  have ha : ENNReal.ofReal (1/2)*K + ENNReal.ofReal (1/2)*K = K := by
    rw [← add_mul,← ENNReal.ofReal_add (by norm_num) (by norm_num),add_halves,
      ENNReal.ofReal_one,one_mul]
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk)).mp
    (le_trans ha.le (he.symm.le.trans (add_le_add le_rfl hv)))

lemma Plan.half (F : Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Pair L h r s H b D (k+1) E U₁ U₂ x y) (l : ℕ) :
    ENNReal.ofReal (1/2) * lump ha v L h r l E x y ≤ value ha v L h r ε l E U₁ U₂ x y :=
  split_half (divide F.meas ..) (F.fin l E x y) ((F.reject e l).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right F.small (by norm_num))) _))

end Bulk.Kiln
