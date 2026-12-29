module

public import Bulk.ShoreSort
public import Bulk.TagGrid

/-! # A position-dependent cycle event in the exact canonical trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset
open scoped ENNReal Nat
variable {Y : ℕ → ℝ → ℝ≥0∞} {Z : ℕ → ℝ≥0∞} {P : ℕ → ℝ}
  {a b t q L r x D ε C T : ℝ} {B n k i m j : ℕ} {v : Space → ℝ≥0∞}
open Filter Topology Limit
open BoseGas2D.Gas (links pairSum)
variable {f : Space → ℝ}

def mask (B : ℕ) (f : Space → ℝ) (a : ℝ) (π : Perm (Fin n)) (K : Tag.Kernel n) :
    Tag.Kernel n := fun X Y => if a ≤ total B f π X then K X Y else 0

lemma dominated (hf : Measurable f) (π : Perm (Fin n)) {K : Tag.Kernel n}
    (hK : IsDominated t K) : IsDominated t (mask B f a π K) where
  measurable := Measurable.ite (measurableSet_le measurable_const
    ((total_meas hf B π).comp measurable_fst)) hK.measurable measurable_const
  nonneg X Y := by unfold mask;split;exact hK.nonneg X Y;exact le_rfl
  le X Y := by
    unfold mask; split
    · exact hK.le X Y
    · exact (hK.nonneg X Y).trans (hK.le X Y)

def event (L : ℝ) (B : ℕ) (f : Space → ℝ) (a : ℝ) (K : Tag.Kernel n) :=
  (n ! : ℝ)⁻¹ * ∑ π : Perm (Fin n), Tag.weight L (mask B f a π K) π

lemma event_nn (hf : Measurable f) {K : Tag.Kernel n} (hK : IsDominated t K) :
    0 ≤ event L B f a K :=
  mul_nonneg (by positivity) (sum_nonneg fun π _ => Tag.weight_nonneg (dominated hf π hK) π)

lemma event_lim (hL : 0 < L) (ht : 0 < t) (hf : Measurable f)
    {Ks : ℕ → Tag.Kernel n} {K : Tag.Kernel n} (hK : ∀ k, IsDominated t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => event L B f a (Ks k)) atTop (𝓝 (event L B f a K)) := by
  have := isFiniteMeasure_cellVol hL n
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun π _ => ?_)
  have h (X Y) : Tendsto (fun k => mask B f a π (Ks k) X Y) atTop
      (𝓝 (mask B f a π K X Y)) := by
    by_cases hh : a ≤ total B f π X
    · simpa only [mask,if_pos hh] using hlim X Y
    · simp only [mask,if_neg hh]
      exact tendsto_const_nhds
  simpa only [Tag.weight, one_mul] using (isFrame_closed hL n π).tendsto_tsum
    hL ht isWeight_one (fun k => dominated hf π (hK k)) h

end Bulk.Shore
