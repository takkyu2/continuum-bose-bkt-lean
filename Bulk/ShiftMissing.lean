module

public import Bulk.ShiftCancel

/-! # If no displacement is available, one Fourier coefficient vanishes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate
open BoseGas2D.Gas.Phase

open Planar Currents
variable {X Δ : Type} [Fintype X] {D : X → Δ} {u : X → ℝ} {r : ℝ} {A : Finset X}

def Missing (D : X → Δ) (u : X → ℝ) (r : ℝ) (A : Finset X) :=
  ∀ x ∈ A, ∀ y ∈ A, D x = D y → u y ≠ u x + r

def kept (u : X → ℝ) (A : Finset X) (t : ℝ) (x : X) : ℂ :=
  if x ∈ A then wave (u x * t) else 0

theorem Missing.cancel (h : Missing D u r A) [DecidableEq Δ] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (t : ι → ℝ),
      ∀ d : Δ, ∀ w : X → ℂ,
        ∑ i, wave (r*t i) * (∑ x, (if D x = d then kept u A (t i) x else 0)*w x) *
          conj (∑ x, (if D x = d then kept u A (t i) x else 0)*w x) = 0 := by
  let P := (A ×ˢ A).filter fun a => D a.1 = D a.2
  let S := P.image fun a => r + u a.1 - u a.2
  have hS : 0 ∉ S := by
    intro hf
    obtain ⟨⟨x,y⟩,hp,he⟩ := Finset.mem_image.mp hf
    obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    exact h x hx y hy hd (by dsimp only at he;linarith)
  obtain ⟨ι,fi,ne,t,ht⟩ := annihilate S hS
  refine ⟨ι,fi,ne,t,fun d w => ?_⟩
  simp only [map_sum,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  by_cases hx : D x = d ∧ x ∈ A
  · by_cases hy : D y = d ∧ y ∈ A
    · have hs : r + u y - u x ∈ S := by
        exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨hy.2,hx.2⟩,
          hy.1.trans hx.1.symm⟩,rfl⟩
      have hh := congrArg (· * (w y * conj (w x))) (ht _ hs)
      simp only [sum_mul,zero_mul,sub_mul,add_mul,sub_eq_add_neg,wave_add] at hh
      refine Eq.trans ?_ hh
      refine sum_congr rfl fun i _ => ?_
      simp only [kept,hx.1,hy.1,hx.2,hy.2,ite_true,map_mul,star_wave]
      ring
    · by_cases he : D y = d
      · simp [he,kept,show y ∉ A from fun h => hy ⟨he,h⟩]
      simp [he]
  · by_cases he : D x = d
    · simp [he,kept,show x ∉ A from fun h => hx ⟨he,h⟩]
    simp [he]

end Bulk.RelayShift
