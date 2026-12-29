module

public import Gas.Counting
public import Bulk.QuotaGrant

/-! # Coding both winding numbers without adding a third shift -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Classical
open scoped ENNReal Nat
open Cut Phase Block Limit GridLower
variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

def pad (z : Plane) : Bulk.Space := WithLp.toLp 2 ![z 0,z 1,0]

def embed (w : Fin 2 → ℤ) : Fin 3 → ℤ := ![w 0,w 1,0]

def code (z : Plane) (w : Fin 2 → ℤ) : ℝ := ∑ a, z a * w a

lemma pad_code (z : Plane) (w : Fin 2 → ℤ) :
    Bulk.RelayShift.code (pad z) (embed w) = code z w := by
  simp [Bulk.RelayShift.code,code,Fin.sum_univ_three,Fin.sum_univ_two,embed,pad]

lemma coding : ∃ z : Plane, Function.Injective (code z) ∧ z 0 ≠ 0 := by
  obtain ⟨b,hb⟩ := Bulk.RelayShift.coding
  let z : Plane := WithLp.toLp 2 ![b 0,b 1]
  refine ⟨z,fun u v he => ?_,Bulk.Roll.nonzero_axis hb 0⟩
  have he' : embed u = embed v := hb (by
    simpa [Bulk.RelayShift.code,code,Fin.sum_univ_three,Fin.sum_univ_two,embed,z] using he)
  funext i
  fin_cases i
  · exact congrFun he' 0
  · exact congrFun he' 1

def basis (i : Fin 2) : Plane := WithLp.toLp 2 fun j => if j=i then 1 else 0

lemma basis_proj (i : Fin 2) (u : Fin n → Fin 2 → ℤ) :
    projected (basis i) u = ∑ j, (u j i : ℝ) := by
  simp [projected,basis,ite_mul]

def center (z : Plane) (L : ℝ) (A y : Fin n → Plane) :=
  level z L y - level z L A - code z (fun a => ⌊level (basis a) L y⌋)

lemma measurable_center (z : Plane) (L : ℝ) (A : Fin n → Plane) :
    Measurable (center z L A) := by
  unfold center code
  fun_prop

lemma shift_code (z : Plane) (u : Fin n → Fin 2 → ℤ) :
    projected z u = code z (∑ i, u i) := by
  simp [projected,code,Finset.sum_apply]

lemma code_add (z : Plane) (u v : Fin 2 → ℤ) : code z (u+v) = code z u + code z v := by
  simp [code,mul_add,Finset.sum_add_distrib]

lemma center_invariant (z : Plane) (hL : 0 < L) (A : Fin n → Plane)
    (g : Move n) (y : Fin n → Plane) :
    center z L A (move L g y) = center z L A y := by
  have e : (fun a => ⌊level (basis a) L (move L g y)⌋) =
      (fun a => ⌊level (basis a) L y⌋) + ∑ i, g.shift i := by
    funext a
    rw [level_move _ hL,basis_proj,← Int.cast_sum,Int.floor_add_intCast,Pi.add_apply,
      Finset.sum_apply]
  unfold center
  rw [e,code_add,level_move _ hL,shift_code]
  ring

lemma center_full (z : Plane) (L : ℝ) (A : Fin n → Plane)
    (g : Move n) (y : Fin n → Plane) :
    ∃ i, center z L A y + code z i = level z L y - level z L A - projected z g.shift := by
  refine ⟨(fun a => ⌊level (basis a) L y⌋) - ∑ i, g.shift i,?_⟩
  have hs (a b) : code z (a-b) = code z a - code z b := by
    simp [code,mul_sub,Finset.sum_sub_distrib]
  rw [center,hs,shift_code]
  ring

end BoseGas2D.Gas.Sheet
