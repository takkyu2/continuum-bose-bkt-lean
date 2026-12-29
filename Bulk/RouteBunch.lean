module

public import Bulk.RouteRelabel

/-! # Selecting labelled edges from the four destination classes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


open Net

def short (m : ℕ) (X : ι → Point) (c : ι → Paint) (z : Point) :=
  ∃ d, (bunch X c z d).card < 8*m

def port (m : ℕ) : Port m ≃ Way × Fin m :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,ways,Fintype.card_fin,Fintype.card_fin])

variable {X : ι → Point} {c : ι → Paint} {z : Point}

omit [DecidableEq ι] in
lemma choose_bunch [Nonempty ι] (m : ℕ) (X : ι → Point) (c : ι → Paint) :
    ∃ f : Point → Slot m → ι,
      (∀ z, ¬short m X c z → ∀ i, X (f z i) = z ∧ c (f z i) = some (port m i.2).1) ∧
      (∀ x, ¬short m X c x → ∀ y, ¬short m X c y → ∀ i k, f x i = f y k → x = y ∧ i = k) := by
  have h (x : Point) (hx : ¬short m X c x) (d : Way) :
      Nonempty ((SetNo × Fin m) ↪ bunch X c x d) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod,Fintype.card_coe,SetNo,Fintype.card_fin]
    exact le_of_not_gt (fun hh => hx ⟨d,hh⟩)
  let g := fun x hx d => Classical.choice (h x hx d)
  let f := fun x (i : Slot m) => if hx : ¬short m X c x then
    (g x hx (port m i.2).1 (i.1,(port m i.2).2)).val else Classical.arbitrary ι
  have he (x : Point) (hx : ¬short m X c x) (i : Slot m) :
      X (f x i) = x ∧ c (f x i) = some (port m i.2).1 := by
    unfold f
    rw [dite_eq_left hx]
    exact (Finset.mem_filter.mp (g x hx (port m i.2).1 (i.1,(port m i.2).2)).property).2
  refine ⟨f,he,?_⟩
  intro x hx y hy i k hh
  have h1 := he x hx i
  have h2 := he y hy k
  rw [hh] at h1
  have e1 := h1.1.symm.trans h2.1
  subst y
  refine ⟨rfl,?_⟩
  have e2 := Option.some.inj (h1.2.symm.trans h2.2)
  simp only [f,dite_eq_left hx] at hh
  rw [e2] at hh
  have h3 := (g x hx (port m k.2).1).injective (Subtype.ext hh)
  exact Prod.ext (Prod.mk.inj h3).1 ((port m).injective (Prod.ext e2 (Prod.mk.inj h3).2))

lemma port_count (d : Way) {p : Port m → Prop}
    (h : ∀ i, (port m i).1 = d → p i) :
    m ≤ (Finset.univ.filter p).card := by
  let f := fun i : Fin m => (port m).symm (d,i)
  have hi : Function.Injective f := fun i k e =>
    congrArg Prod.snd ((port m).symm.injective e)
  have hs : Finset.univ.image f ⊆ Finset.univ.filter p := by
    intro i he
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h _ (by simp [f])⟩
  simpa [Finset.card_image_of_injective _ hi] using Finset.card_le_card hs

end Bulk.Route
