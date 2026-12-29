module

public import Bulk.RailCells

/-! # Picking independent binary rows for all surviving directed edges -/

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


omit [DecidableEq ι] in
lemma allocate (D : Board ι k) (π : Perm ι) (c : ι → Paint) (M : ℕ) :
    ∃ κ : Kept (flag D π M c) M ↪ ι, Pick D π c κ := by
  let m := flag D π M c
  let bank (e : Edge k) := Route.bunch (location D π) c (index e.1) (direction.symm e.2)
  have hs (e : Edge k) (he : m e = false) : Nonempty (Fin M ↪ bank e) := by
    have hd : 8*M ≤ (bank e).card := le_of_not_gt fun hl => by
      have ht := (disabled D π M c e).mpr ⟨direction.symm e.2,hl⟩
      exact Bool.false_ne_true (he.symm.trans ht)
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_coe]
    omega
  let f (e : Edge k) (he : m e = false) := Classical.choice (hs e he)
  let g (t : Kept m M) := (f t.1.1 t.2 t.1.2).val
  have hg (t : Kept m M) :
      (D.home (g t) = t.1.1.1 ∧ Capable D (g t) (π (g t))) ∧
      c (g t) = some (direction.symm t.1.1.2) := by
    rw [← location_eq]
    exact (mem_filter.mp (f t.1.1 t.2 t.1.2).property).2
  have hi : Function.Injective g := by
    rintro ⟨⟨e,i⟩,he⟩ ⟨⟨e',i'⟩,he'⟩ hx
    have h₁ := hg ⟨(e,i),he⟩
    have h₂ := hg ⟨(e',i'),he'⟩
    rw [hx] at h₁
    have hh : e = e' := Prod.ext (h₁.1.1.symm.trans h₂.1.1)
      (direction.symm.injective (Option.some.inj (h₁.2.symm.trans h₂.2)))
    subst e'
    have : i = i' := (f e he).injective (Subtype.ext hx)
    subst i'
    rfl
  exact ⟨⟨g,hi⟩,fun t => (hg t).1.1,fun t => (hg t).2,fun t => (hg t).1.2⟩

end Bulk.Rail
