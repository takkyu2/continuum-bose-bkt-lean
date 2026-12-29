module

public import Bulk.BatchBlock

/-! # All previously frozen points are charged to their original labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open PieceBounds
variable {m n k : ℕ} {L r : ℝ}

/-- Each difference from the original row is witnessed by a frozen point.
The same configuration witnesses all differences at once. -/
structure Fits (L r : ℝ) (u : Rows n) (v : Fin k → Fin n) (h : Rows k) : Prop where
  inj : Function.Injective v
  laws : Laws h
  below : ∀ i x, h i x ≤ u (v i) x
  witness : ∃ Y : Sites n, ∀ i x, h i x ≠ u (v i) x →
    ∃ j, j ∉ Set.range v ∧ u j (Y j) ≠ 0 ∧ torusNorm L (x-Y j) ≤ r

variable {u : Rows n} {v : Fin k → Fin n} {h : Rows k}

lemma fits (hh : Laws u) (L r : ℝ) : Fits L r u id u :=
  ⟨Function.injective_id,hh,fun _ _ => le_rfl,0,fun _ _ h => (h rfl).elim⟩

lemma Fits.freeze {l : ℕ} (f : Fits L r u v h)
    {a : Fin m → Fin k} {b : Fin l → Fin k}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j)
    (y : Sites l) (hy : base L r (h ∘ b) y ≠ 0) :
    Fits L r u (v ∘ a) (block L r (h ∘ a) y) := by
  refine ⟨f.inj.comp ha,(f.laws.sub a).frozen L r y,?_,?_⟩
  · intro i x
    exact le_trans (show block L r (h ∘ a) y i x ≤ h (a i) x by
      unfold block;split <;>simp) (f.below _ _)
  obtain ⟨Y,hY⟩ := f.witness
  let Y' := Function.extend (v ∘ b) y Y
  refine ⟨Y',fun i x hx => ?_⟩
  by_cases hEq : h (a i) x = u (v (a i)) x
  · have ht : ¬ ∀ j, r < torusNorm L (x - y j) := by
      intro ht;exact hx (by simp [block,ht,hEq])
    push Not at ht
    obtain ⟨j,hj⟩ := ht
    refine ⟨v (b j),?_,?_⟩
    · rintro ⟨i',he⟩;exact hab i' j (f.inj he)
    rw [show Y' (v (b j)) = y j from (f.inj.comp hb).extend_apply _ _ _]
    exact ⟨fun he => nonzero hy j (le_bot_iff.mp ((f.below _ _).trans_eq he)),hj⟩
  · obtain ⟨j,hj,hn,hr⟩ := hY _ _ hEq
    refine ⟨j,fun ⟨i',he⟩ => hj ⟨a i',he⟩,?_⟩
    rw [show Y' j = Y j from Function.extend_apply' _ _ _ (fun ⟨k,hk⟩ => hj ⟨b k,hk⟩)]
    exact ⟨hn,hr⟩

end Bulk.Batch
