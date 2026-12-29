module

public import Bulk.RoadRemove

/-! # The lower tail holds even when the discarded sites are chosen after marking -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Road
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
open Gate Wire
variable {F : Fin n → Space} {I W : Finset (Fin n)} {P : Finset (Fin m)} {o : Space}


def thin (L R N M : ℝ) (O : Fin m → Space) (F : Fin n → Space) (π : Perm (Fin n)) (k : ℕ)
    (I W : Finset (Fin n)) :=
  ∃ P : Finset (Fin m), N ≤ (retain L R O F I P).card ∧
    ((hits π k (retain L R O F I P) W).card:ℝ) < M

lemma thin_bound (hi : ∀ i ∈ I, k < (orbit π i).card)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hk : k*α ≤ 1/2)
    (L R N M : ℝ) (O : Fin m → Space) (F : Fin n → Space) :
    chance (markWeight α) (thin L R N M O F π k I) ≤
      (2:ℝ)^m * Real.exp (M-N*α/4) := by
  let P := fun (P : Finset (Fin m)) (W : Finset (Fin n)) =>
    N ≤ (retain L R O F I P).card ∧ ((hits π k (retain L R O F I P) W).card:ℝ) < M
  have hw := Sail.law (ι:=Fin n) ha ha'
  have he (U : Finset (Fin m)) : chance (markWeight α) (P U) ≤ Real.exp (M-N*α/4) := by
    by_cases h : N ≤ (retain L R O F I U).card
    · refine (hw.chance_mono (q:=fun W => ((hits π k (retain L R O F I U) W).card:ℝ) < M)
        (fun _ h => h.2)).trans ?_
      exact (Sail.tail (S:=retain L R O F I U) (fun i hi' => hi i (mem_sdiff.mp hi').1)
        ha ha' hk M).trans (Real.exp_le_exp.mpr (by gcongr))
    rw [impossible _ (fun _ hu => h hu.1)]
    exact (Real.exp_pos _).le
  refine (hw.union_est (s:=univ) P (by rintro W ⟨U,hU⟩;exact ⟨U,mem_univ _,hU⟩)).trans ?_
  simpa [Fintype.card_finset] using sum_le_sum (s:=univ) (fun U _ => he U)

end Bulk.Road
