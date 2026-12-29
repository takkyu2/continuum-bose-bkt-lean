module

public import Bulk.ShiftCode

/-! # No compactness of the unlabelled phase is needed for a finite-valued loss -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {z : Space} {w : Fin 3 → ℤ} {D J H t : ℝ}

lemma range_price : (Set.range (price z w D J)).Finite := by
  apply (show ({0,1,J,1+J}:Set ℝ).Finite by simp).subset
  rintro _ ⟨t,rfl⟩
  unfold price
  split_ifs <;> simp

open scoped Pointwise in
lemma finite_values {X : Type} (S : Finset X) (H : X → ℝ) {p : ℝ → ℝ}
    (hp : (Set.range p).Finite) : (Set.range (fun b => ∑ x ∈ S, p (H x - b))).Finite := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    refine (hp.add ih).subset ?_
    rintro _ ⟨b,rfl⟩
    exact ⟨_,⟨H i - b,rfl⟩,_,⟨b,rfl⟩,(sum_insert (f:=fun x => p (H x - b)) hi).symm⟩

lemma minimum_price {X : Type} (S : Finset X) (H : X → ℝ) : ∃ a : ℝ,
    ∀ b, ∑ x ∈ S, price z w D J (H x - a) ≤ ∑ x ∈ S, price z w D J (H x - b) := by
  have h := finite_values S H (range_price (z:=z) (w:=w) (D:=D) (J:=J))
  have hn : h.toFinset.Nonempty := ⟨_,h.mem_toFinset.mpr ⟨0,rfl⟩⟩
  obtain ⟨v,hv,hb⟩ := exists_min_image h.toFinset id hn
  obtain ⟨a,rfl⟩ := h.mem_toFinset.mp hv
  exact ⟨a,fun b => hb _ (h.mem_toFinset.mpr ⟨b,rfl⟩)⟩

end Bulk.RelayShift
