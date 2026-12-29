module

public import Bulk.FlockTurn

/-! # A transposition interchanges the two possible first returns -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half

open Wire Flock

lemma bool_hit (σ : Perm Bool) : σ.SameCycle false true ↔ σ false = true := by
  constructor
  · intro h
    cases e : σ false with
    | false =>
      have he : true = false := propagate h (p := fun i => i = false) rfl
        (fun i hi => hi.symm ▸ e)
      contradiction
    | true => rfl
  · intro e
    rw [← e,Perm.sameCycle_apply_right]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}

lemma toggle_left (π : Perm ι) (hne : i ≠ j) :
    (swap i j * π).SameCycle i j ↔ ¬π.SameCycle i j := by
  let d : Bool → ι := fun b => if b then j else i
  have hd : Function.Injective d := by
    intro a b
    cases a <;> cases b <;> simp [d,hne,hne.symm]
  have he : Flock.turn hd (swap false true) = swap i j := by
    ext a
    by_cases h : a ∈ pins d
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
      rw [turn_label]
      cases b <;> simp [d]
    rw [turn_off hd _ _ h,swap_apply_of_ne_of_ne]
    · exact fun e => h (e.symm ▸ on_pin d false)
    · exact fun e => h (e.symm ▸ on_pin d true)
  obtain ⟨σ,hσ⟩ := order_exists π hd
  have ht := hσ.turn hd (swap false true)
  rw [he] at ht
  change (swap i j * π).SameCycle (d false) (d true) ↔ ¬π.SameCycle (d false) (d true)
  rw [← (show (swap false true * σ).SameCycle false true ↔
      (swap i j * π).SameCycle (d false) (d true) from ⟨ht.link,ht.reflect hd⟩),
    ← (show σ.SameCycle false true ↔ π.SameCycle (d false) (d true) from ⟨hσ.link,hσ.reflect hd⟩),
    bool_hit,bool_hit,Perm.mul_apply]
  cases σ false <;> simp

lemma toggle (π : Perm ι) (hne : i ≠ j) :
    (π * swap i j).SameCycle i j ↔ ¬π.SameCycle i j := by
  rw [← Perm.sameCycle_inv,mul_inv_rev,swap_inv,toggle_left _ hne,Perm.sameCycle_inv]

end Bulk.Half
