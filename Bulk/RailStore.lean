module

public import Bulk.RailPick

/-! # Swapping the chosen bits with an independent string of coins -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}


def store (κ : Kept m M ↪ ι) (a : ι → Bool) (u : Coins k M) : Coins k M :=
  fun e l => if h : m e = false then a (κ ⟨(e,l),h⟩) else u e l

def replace (κ : Kept m M ↪ ι) (t : (ι → Bool) × Coins k M) :=
  (write κ t.1 t.2,store κ t.1 t.2)

omit [Fintype ι] [DecidableEq ι] [NeZero k] in
lemma twice (κ : Kept m M ↪ ι) : Function.Involutive (replace κ) := by
  rintro ⟨a,u⟩
  refine Prod.ext ?_ ?_
  · change write κ (write κ a u) (store κ a u) = a
    funext i
    by_cases hi : i ∈ Set.range κ
    · obtain ⟨t,rfl⟩ := hi
      rw [write_at,store,dite_eq_left t.2]
    rw [write_out hi,write_out hi]
  change store κ (write κ a u) (store κ a u) = u
  funext e l
  by_cases h : m e = false
  · rw [store,dite_eq_left h,write_at]
  rw [store,dite_eq_right h,store,dite_eq_right h]

lemma Pick.swap_sum (h : Pick D π c κ) (f : (ι → Bool) → ℝ≥0∞) :
    (∑ a, ∑ u : Coins k M, mass D r π c a * f (write κ a u)) =
      ∑ a, ∑ _u : Coins k M, mass D r π c a * f a := by
  have he := Equiv.sum_comp (twice κ).toPerm (fun t => mass D r π c t.1 * f t.1)
  simp only [Fintype.sum_prod_type,Function.Involutive.coe_toPerm,replace,h.fair] at he
  exact he

end Bulk.Rail
