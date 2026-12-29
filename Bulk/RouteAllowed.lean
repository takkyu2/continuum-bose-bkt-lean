module

public import Bulk.RouteTable

/-! # Admissibility depends only on the two endpoint classes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type}


open scoped ENNReal

namespace Table

def Allowed (D : Table ι) (t : State ι) :=
  ∀ i d, t.2 i = some d → D.Eligible i (t.1 i) d

def Fits (D : Table ι) (t : State ι) :=
  (∀ i, t.2 i ≠ none → D.startOK i) ∧
    (∀ k z, receive D.cell t.1 t.2 k = inl z → D.endOK z k)

variable {D : Table ι} {t : State ι} {α β : Perm ι}

lemma allowed_iff : D.Allowed t ↔ D.Fits t := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp hi
      exact (h i d hd).1
    · intro k z he
      obtain ⟨i,rfl⟩ := t.1.surjective k
      rw [receive_apply] at he
      cases hc : t.2 i with
      | none => simp [land,hc] at he
      | some d =>
        rw [land_on hc] at he
        rw [← Sum.inl.inj he]
        exact (h i d hc).2
  · rintro ⟨h,g⟩ i d he
    exact ⟨h i (by simp [he]),g _ _ (by rw [receive_apply,land_on he])⟩

lemma allowed_move (h : Legal D.cell t α β) :
    D.Allowed (move α β t) ↔ D.Allowed t := by
  rw [allowed_iff,allowed_iff]
  change ((∀ i, t.2 (α i) ≠ none → D.startOK i) ∧
    (∀ k z, receive D.cell (β*t.1*α) (t.2 ∘ α) k = inl z → D.endOK z k)) ↔ _
  simp only [ne_eq,same_off h.1,receive_eq h.1 h.2,Fits]

lemma back_move (h : Legal D.cell t α β) (he : D.Allowed t) :
    D.back t.1 = D.back (move α β t).1 := by
  refine D.invariant _ _ fun i hi => ?_
  have h0 := not_not.mp (mt ((allowed_iff.mp he).1 i) hi)
  exact (both_off h.1 h.2 h0).symm

end Table

end Bulk.Route
