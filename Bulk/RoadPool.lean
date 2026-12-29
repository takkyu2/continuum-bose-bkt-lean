module

public import Bulk.WatchUnion

/-! # Population of nearby labels in the full and permuted pictures -/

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


def pool (L A : ℝ) (O : Fin m → Space) (F : Fin n → Space) :=
  univ.filter fun i => Mast.At L A O (F i)

def group (L b : ℝ) (F : Fin n → Space) (i : Fin n) :=
  univ.filter fun l => torusNorm L (F l-F i) ≤ b/3

lemma pool_cap (ho : Cane.Separated L A O) (ha : 0 < A) (F : Fin n → Space) :
    ((pool L A O F).card:ℝ) ≤ population L A O F := by
  have h (i : Fin n) : (if Mast.At L A O (F i) then (1:ℝ) else 0) ≤ Cane.field L A O (F i) := by
    split
    next he =>
      obtain ⟨j,hj⟩ := he
      exact on_site ho ha ⟨j,Cane.inside_mono hj (by linarith)⟩
    exact ENNReal.toReal_nonneg
  have ht := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht

lemma pop_stop (L A : ℝ) (O : Fin m → Space) (π : Perm (Fin n)) (Y : Paths n j) (k : ℕ) :
    population L A O (stop π Y k) = population L A O (Harbor.head Y) :=
  Equiv.sum_comp (π^k) fun i => Cane.field L A O (Y i 0)

lemma self_group (L : ℝ) (hb : 0 < b) (F : Fin n → Space) (i : Fin n) : i ∈ group L b F i := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [sub_self]
  have he := Choice.torusNorm_le L 0 0
  rw [period_zero,add_zero,norm_zero] at he
  exact he.trans (by positivity)

lemma separate (hb : 0 < b) (he : b ≤ torusNorm L (F i-F w')) :
    Disjoint (group L b F i) (group L b F w') := by
  rw [disjoint_left]
  intro l hl hl'
  have := (mem_filter.mp hl).2
  rw [Choice.torusNorm_sub_comm] at this
  linarith [(mem_filter.mp hl').2,triangle L (F i) (F l) (F w')]

end Bulk.Road
