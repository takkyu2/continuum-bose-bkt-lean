module

public import Bulk.SheetCode
public import Gas.Coins
public import Bulk.RotorRate

/-! # Two disjoint families of planar coin arrays -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Finset Classical
open scoped ENNReal
open Planar Phase
open Bulk.RelayShift (Pairs Hits factor flipAvg pool avg)
variable {n b M u : ℕ} [NeZero n] {m : Mask n} {z : Plane}

abbrev Row (b : ℕ) := (Fin b ⊕ Fin b)
abbrev Data (n : ℕ) := ℝ × (Vertex n → ℤ)

def order (M b : ℕ) : Row b × Fin M ≃ Fin (M*(2*b)) :=
  Fintype.equivOfCardEq (by simp [Row,← two_mul,mul_comm,← mul_two])

def pack (n M b : ℕ) : (Row b → Coins n M) ≃ Coins n (M*(2*b)) where
  toFun x e i := x ((order M b).symm i).1 e ((order M b).symm i).2
  invFun y j e i := y e (order M b (j,i))
  left_inv x := by funext j e i;simp
  right_inv y := by funext e i;simp

def entry (z : Plane) (m : Mask n) (x : Coins n M) : Data n :=
  (flux z (current m x),divergence (current m x))

omit [NeZero n] in
lemma current_pack (m : Mask n) (x : Row b → Coins n M) :
    current m (pack n M b x) = ∑ i, current m (x i) := by
  funext e
  simp only [current,Finset.sum_apply]
  cases m e
  · rw [← Equiv.sum_comp (order M b),Fintype.sum_prod_type]
    simp [pack]
  · simp

lemma entry_pack (z : Plane) (m : Mask n) (x : Row b → Coins n M) :
    (∑ i, entry z m (x i)) = entry z m (pack n M b x) := by
  simp only [entry,current_pack]
  have h (S : Finset (Row b)) :
      ∑ i ∈ S, (flux z (current m (x i)),divergence (current m (x i))) =
        (flux z (∑ i ∈ S, current m (x i)),divergence (∑ i ∈ S, current m (x i))) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [sum_empty,sum_empty]
      apply Prod.ext
      · simp [flux]
      · funext i
        simp [Planar.divergence]
    | @insert a S ha ih =>
      rw [sum_insert ha,sum_insert ha,ih,flux_add,Groups.div_add]
      rfl
  exact h univ

end BoseGas2D.Gas.Sheet
