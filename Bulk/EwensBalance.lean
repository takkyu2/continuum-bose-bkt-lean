module

public import Bulk.EwensTurn
public import Bulk.EwensRepeat

/-! # Representing each sampled transposition by a single bounded spatial score -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

open Half (pick score reverseScore)

def pool (u : ι → V) (G : (J → ι) → ℝ) :=
  ∑ i, avg (iid J (pick u i)) G

omit [DecidableEq ι] in
lemma collect (u : ι → V) (G : (ι → ℝ) → ι → ι → ℝ) :
    ∑ l, avg (pick u l) (fun i => avg (pick u l) (fun j => G (pick u l) i j)) =
    ∑ i, ∑ j, pick u i j * G (pick u i) i j := by
  let f (i : ι) := avg (pick u i) (fun j => G (pick u i) i j)
  change _ = ∑ i, f i
  rw [← row_sum u f]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  by_cases h : u l = u i
  · unfold f
    rw [same_row u h]
  simp [pick,h]

def conditioned (u : ι → V) (a b : J) (G : Perm ι → (J → ι) → ℝ)
    (π : Perm ι) (i j : ι) :=
  avg (iid J (pick u i)) fun s => G π (update (update s a i) b j)

lemma score_eq (u : ι → V) (a b : J) (G : Perm ι → (J → ι) → ℝ) (π : Perm ι) :
    score u (conditioned u a b G) π = pool u (G π) := by
  unfold Half.score conditioned
  rw [← collect u (fun p i j => avg (iid J p) fun s => G π (update (update s a i) b j))]
  exact sum_congr rfl fun l _ => insert_two (pick_unit u l) a b (G π)

lemma reverse_eq (u : ι → V) (hab : a ≠ b) (F : RelationTest J) (σ : Perm J) (π : Perm ι) :
    reverseScore u (conditioned u a b (shifted F σ)) π =
    pool u (shifted F (σ * swap a b) π) := by
  rw [← score_eq u a b (shifted F (σ * swap a b)) π]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (fun t => pick u i j * t) ?_
  unfold conditioned
  refine sum_congr rfl fun s _ => ?_
  have h := exchange F σ π (update (update s a i) b j) a b
  rw [update_of_ne hab,update_self,update_self] at h
  exact congrArg (fun t => iid J (pick u i) s * t) h

lemma conditioned_mem (u : ι → V) (a b : J) {F : RelationTest J} (hF : Bounded F)
    (σ : Perm J) (π : Perm ι) (i j : ι) :
    0 ≤ conditioned u a b (shifted F σ) π i j ∧ conditioned u a b (shifted F σ) π i j ≤ 1 := by
  have hp := iid_unit J (pick_unit u i)
  exact ⟨hp.nonneg (fun _ => (shifted_mem hF _ _ _).1),
    hp.bound (fun _ => (shifted_mem hF _ _ _).2)⟩

end Bulk.Ewens
