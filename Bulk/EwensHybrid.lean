module

public import Bulk.EwensView

/-! # Telescoping over the coordinates of an independent sample -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

def expectation (p : ι → ℝ) (F : RelationTest J) (π : Perm ι) :=
  avg (iid J p) (observe F π)

lemma hybrid {F : RelationTest J} (hF : Bounded F) (hp : UnitLaw p) (hq : UnitLaw q)
    (hθ : 0 ≤ θ) (hb : ∀ C, |portion π p C - portion π q C| ≤ θ) :
    expectation p F π ≤ expectation q F π + (Fintype.card J:ℝ)^2 * θ := by
  let law (S : Finset J) (a : J) := if a ∈ S then p else q
  have hu (S : Finset J) (a : J) : UnitLaw (law S a) := by unfold law;split <;> assumption
  let v := (Fintype.card J:ℝ)*θ
  let m (S : Finset J) := avg (prodLaw (law S)) (observe F π)
  have bound (S : Finset J) : m S ≤ expectation q F π + S.card * v := by
    induction S using Finset.induction_on with
    | empty => simp [m,expectation,iid,law]
    | @insert a S ha ih =>
      have h (b : J) (hb : b ≠ a) : law S b = law (insert a S) b := by simp [law,hb]
      have h₁ := resample a (hu S a) h (observe F π)
      have h₂ := resample a (hu S a) (w':=law S) (fun _ _ => rfl) (observe F π)
      have h₃ : m (insert a S) ≤ m S + v := by
        unfold m
        rw [← h₁,← h₂]
        conv_rhs => rhs;rw [← (prod_unit (hu S)).const v]
        rw [← avg_add]
        apply (prod_unit (hu S)).mono
        intro s
        rw [show law (insert a S) a = p by simp [law],
          show law S a = q by simp [law,ha]]
        exact replace_bound hF hp hq hθ hb s a
      rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
      linarith
  simpa only [m,law,mem_univ,↓reduceIte,expectation,iid,card_univ,v,sq,mul_assoc] using bound univ

end Bulk.Ewens
