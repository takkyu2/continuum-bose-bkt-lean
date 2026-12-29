module

public import Bulk.RouteDouble

/-! # Shuffling particles inside each class -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


variable {V : Type*} {f : ι → V} {α β : Perm ι}

def Keeps (f : ι → V) (α : Perm ι) := ∀ i, f (α i) = f i

omit [Fintype ι] [DecidableEq ι] in
lemma Keeps.inv (h : Keeps f α) : Keeps f α⁻¹ :=
  fun i => (by simpa using (h (α⁻¹ i)).symm)

omit [Fintype ι] [DecidableEq ι] in
lemma keeps_inv : Keeps f α⁻¹ ↔ Keeps f α := ⟨fun h => by simpa using h.inv,Keeps.inv⟩

omit [Fintype ι] [DecidableEq ι] in
lemma Keeps.mul (h : Keeps f α) (g : Keeps f β) : Keeps f (α * β) :=
  fun i => (h (β i)).trans (g i)

omit [Fintype ι] in
lemma keeps_swap {i k : ι} (h : f i = f k) : Keeps f (swap i k) := by
  intro t
  by_cases hi : t = i
  · simpa [hi] using h.symm
  by_cases hk : t = k
  · simpa [hk] using h
  simp [swap_apply_of_ne_of_ne hi hk]

def shuffles (f : ι → V) := Finset.univ.filter (Keeps f)

def shuffle (f : ι → V) (α : Perm ι) := mark (Keeps f α) / (shuffles f).card

lemma shuffle_unit (f : ι → V) : UnitLaw (shuffle f) := by
  refine ⟨fun α => div_nonneg (mark_nn _) (Nat.cast_nonneg _),?_⟩
  have h1 : (shuffles f).Nonempty :=
    ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
  unfold shuffle mark
  rw [← Finset.sum_div,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact div_self (Nat.cast_pos.mpr (Finset.card_pos.mpr h1)).ne'

lemma shuffle_ne (h : shuffle f α ≠ 0) : Keeps f α := by
  by_contra he
  exact h (by rw [shuffle,mark_false he,zero_div])

lemma shuffle_inv (f : ι → V) (α : Perm ι) : shuffle f α⁻¹ = shuffle f α := by
  simp only [shuffle,keeps_inv]

lemma shuffle_mul (h : Keeps f β) (α : Perm ι) : shuffle f (β*α) = shuffle f α := by
  have he : Keeps f (β*α) ↔ Keeps f α :=
    ⟨fun hh => by simpa using h.inv.mul hh,h.mul⟩
  rw [shuffle,he,shuffle]

end Bulk.Route
