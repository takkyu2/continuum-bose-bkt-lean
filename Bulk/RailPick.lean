module

public import Bulk.RailStationary

/-! # Retaining full binary choices on the selected rows -/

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


structure Pick (D : Board ι k) (π : Perm ι) (c : ι → Paint) (κ : Kept m M ↪ ι) : Prop where
  home : ∀ t, D.home (κ t) = t.1.1.1
  paint : ∀ t, c (κ t) = some (direction.symm t.1.1.2)
  full : ∀ t, Capable D (κ t) (π (κ t))

def write (κ : Kept m M ↪ ι) (a : ι → Bool) (u : Coins k M) :=
  Function.extend κ (fun t => u t.1.1 t.1.2) a

omit [Fintype ι] [DecidableEq ι] [NeZero k] in
lemma write_at (κ : Kept m M ↪ ι) (a : ι → Bool) (u : Coins k M) (t : Kept m M) :
    write κ a u (κ t) = u t.1.1 t.1.2 := κ.injective.extend_apply _ _ _

omit [Fintype ι] [DecidableEq ι] [NeZero k] in
lemma write_out (hi : i ∉ Set.range κ) : write κ a u i = a i :=
  Function.extend_apply' _ _ _ hi

omit [Fintype ι] [DecidableEq ι] [NeZero k] in
lemma Pick.site_eq (h : Pick D π c κ) (u : Coins k M) (t : Kept m M) :
    site D (κ t) (direction.symm t.1.1.2) (write κ a u (κ t)) = cellOf u t := by
  rw [site,h.home,write_at,Equiv.apply_symm_apply];rfl

omit [DecidableEq ι] [NeZero k] in
lemma Pick.fair (h : Pick D π c κ) (a : ι → Bool) (u : Coins k M) :
    mass D r π c (write κ a u) = mass D r π c a := by
  unfold mass draw
  refine congrArg (_ * ·) (congrArg ENNReal.ofReal (prod_congr rfl fun i _ => ?_))
  by_cases hi : i ∈ Set.range κ
  · obtain ⟨t,rfl⟩ := hi
    rw [h.paint,ticket,ticket,price,price,ite_eq_left (h.full t _ _),ite_eq_left (h.full t _ _)]
  rw [write_out hi]

end Bulk.Rail
