module

public import Bulk.LaneBound

/-! # The exterior consists of complete one-period legs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Yard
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


def strip (π : Perm (Fin n)) (k : ℕ) (P : Paths n j) (i : Fin n) : Paths (k+1) j :=
  fun t => P (path π i t.val)

def spare (π : Perm (Fin n)) (k : ℕ) (G : Finset (Fin n)) :=
  univ.filter fun w => ∀ i ∈ G, ∀ t : Fin (k+1), path π i t.val ≠ w

@[simp] lemma mem_spare :
    i ∈ spare π k G ↔ ∀ l ∈ G, ∀ t : Fin (k+1), path π l t.val ≠ i := by simp [spare]

lemma spare_anti (hs : G ⊆ I) : spare π k I ⊆ spare π k G :=
  fun _ hi => mem_spare.mpr fun _ hw => mem_spare.mp hi _ (hs hw)

lemma not_spare (hi : i ∈ G) : i ∉ spare π k G :=
  fun hx => mem_spare.mp hx i hi 0 (Sail.zero ..)

lemma terminal (hg : G ⊆ starts π (k+1) W) (hi : i ∈ starts π (k+1) W) :
    path π i (k+1) ∈ spare π k G := by
  refine mem_spare.mpr fun w hw t he => ?_
  exact t.isLt.ne (distinct (mem_starts.mp (hg hw)) (mem_starts.mp hi) t.isLt.le le_rfl he).2

lemma free (hg : G ⊆ starts π (k+1) W) (hi : i ∈ starts π (k+1) W) (hi' : i ∉ G)
    (t : Fin (k+1)) : path π i t.val ∈ spare π k G := by
  refine mem_spare.mpr fun w hw u he => ?_
  have hh := (distinct (mem_starts.mp (hg hw)) (mem_starts.mp hi) u.isLt.le t.isLt.le he).1
  exact hi' (hh ▸ hw)

lemma before (hi : i ∈ spare π k G) : π i ∈ G ∨ π i ∈ spare π k G := by
  by_cases he : π i ∈ G
  · exact Or.inl he
  refine Or.inr (mem_spare.mpr fun w hw t he' => ?_)
  cases t using Fin.cases with
  | zero => exact he (by simpa using he' ▸ (show path π w (0 : Fin (k+1)).val ∈ G by simpa))
  | succ t =>
    rw [Fin.val_succ,Sail.step] at he'
    exact mem_spare.mp hi w hw t.castSucc (π.injective he')

end Bulk.Yard
