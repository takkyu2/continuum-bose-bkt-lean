module

public import Bulk.CabinPair

/-! # Summable time gaps for returns to the same string -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)


def units := Packing.K * (√(4*Real.pi))^3

lemma units_pos : 0 < units := by have := Packing.K_pos;unfold units;positivity

lemma scaled (hb : 0 < β) (hk : 0 < k) :
    crest (k*β) = (units/(√β)^3)*vacuum k := by
  have hk' : 0 < (k:ℝ) := by positivity
  have he : (4*Real.pi*k)^(3/2:ℝ) = (√(4*Real.pi*k))^3 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  unfold crest units vacuum
  rw [Real.rpow_neg (by positivity),he,Real.sqrt_mul (show 0 ≤ (k:ℝ) by positivity),
    Real.sqrt_mul (show 0 ≤ 4*Real.pi by positivity)]
  field_simp

def row (i w : Fin n) := Arc.factor * (vacuum (w-i).val + vacuum (i-w).val)

lemma row_nn (i w : Fin n) : 0 ≤ row i w :=
  mul_nonneg Arc.factor_pos.le (add_nonneg (Arc.vac_nn _) (Arc.vac_nn _))

lemma row_swap (i w : Fin n) : row i w = row w i := by unfold row; rw [add_comm]

lemma row_sum (a : Fin n) : ∑ b, row a b ≤ Arc.rate := by
  letI : NeZero n := ⟨by have := a.isLt;omega⟩
  have h₁ : ∑ b : Fin n, vacuum (a-b).val = ∑ b : Fin n, vacuum b.val :=
    Equiv.sum_comp (Equiv.subLeft a) fun z => vacuum z.val
  have h₂ : ∑ b : Fin n, vacuum (b-a).val = ∑ b : Fin n, vacuum b.val :=
    Equiv.sum_comp (Equiv.subRight a) fun z => vacuum z.val
  unfold row Arc.rate
  rw [← Finset.mul_sum,Finset.sum_add_distrib,h₁,h₂]
  exact mul_le_mul_of_nonneg_left (add_le_add (Arc.total_vac n) (Arc.total_vac n)) Arc.factor_pos.le

end Bulk.Cabin
