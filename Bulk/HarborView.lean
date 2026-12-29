module

public import Bulk.HarborSplit
public import Bulk.HarborBits

/-! # Estimating the weight of a prescribed list at a fixed configuration -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Harbor
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}

def target (P : Vec Space r) (W : Paths (r+p) j) (τ : Perm (Fin (r+p))) :=
  ends P (head W) ∘ τ

def detached (v : Space → ℝ≥0∞) (L h R s : ℝ) (O : Fin m → Space) (l : ℕ)
    (τ : Perm (Fin (r+p))) (X : Canal.Matrix r (k+1) j) (W : Paths (r+p) j) :=
  (∏ i, Canal.weight L h R s O (dest W i) (X i)) *
    gas v L h l W (target (initial X) W τ)

lemma point_le (v : Space → ℝ≥0∞) (hh : 0 < h) (L R s : ℝ) (O : Fin m → Space)
    (l : ℕ) (e : Deck.Map (Fin n) (k+1) r) (hn : n = r*(k+1+1)+p)
    (σ : Perm (Back r p)) (Y : Paths n j) :
    assigned L R s O e Y * full v L h l (Deck.join e hn σ) Y ≤
      detached v L h R s O l (finSumFinEquiv.permCongr σ) (part e Y) (rest e hn Y) := by
  have he : assigned L R s O e Y =
      ∏ i, Deck.flag (Fail L R s O (part e Y i) (dest (rest e hn Y) i)) := by
    simp only [dest,last_read];rfl
  rw [he,full,Shore.dens,kinetic,detached,gas]
  simp only [Canal.weight,Finset.prod_mul_distrib,target]
  let D := ∏ i, Deck.flag (Fail L R s O (part e Y i) (dest (rest e hn Y) i))
  refine le_trans (mul_le_mul_right (mul_le_mul_right (fac_le.mpr (neg_le_neg
    (exterior v L hh l e hn Y))) _) D) ?_
  unfold D
  exact le_of_eq (by ring)

end Bulk.Harbor
