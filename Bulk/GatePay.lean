module

public import Bulk.GateReady

/-! # Pay for a failed terminal test using the two exposure sums -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gate
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open Cove Porch Sail Basin Quay
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
variable {π : Perm (Fin n)} {i w' : Fin n} {N : ℝ}


lemma paid (hh : 0 < h) (hb : 0 < b) (hl : b ≤ L)
    (ho : Cane.Separated L R O) (hR : 0 < R) (hr : 3*r ≤ 2*R)
    {S : Finset (Fin n)}
    (hx : ∀ i ∈ S, Mast.At L R O (start Y i))
    (hy : ∀ i ∈ S, Mast.At L R O (stop π Y k i))
    (hs : ∀ i ∈ S, ∀ l ∈ S, i ≠ l → Spaced L b π Y k i l) :
    H*(S.card:ℝ) ≤ H*(S.filter (cheap L h r H π Y k)).card + 2*seen L h R b O k Y := by
  have h₁ := hazard_le hh hb hl (fun i hi l hli h => (hs l hli i hi h.symm).1) ho hR hr hx k Y
  have h₂ := hazard_le hh hb hl (fun i hi l hli h => (hs l hli i hi h.symm).2) ho hR hr hy k Y
  have h₃ (i : Fin n) : H ≤ (if cheap L h r H π Y k i then H else 0) +
      (hazard L h r k (start Y i) Y + hazard L h r k (stop π Y k i) Y) := by
    have h₄ := hazard_nn hh L r k (start Y i) Y
    have h₅ := hazard_nn hh L r k (stop π Y k i) Y
    split
    · linarith
    next he =>
      by_contra! hl'
      exact he ⟨by linarith,by linarith⟩
  have h₄ := sum_le_sum (s:=S) (fun i _ => h₃ i)
  rw [sum_const,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h₄
  linarith only [h₁,h₂,h₄]

end Bulk.Gate
