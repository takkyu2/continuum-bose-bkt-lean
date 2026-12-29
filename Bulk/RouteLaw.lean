module

public import Bulk.RouteShuffle

/-! # The induced law on wires and its support -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


variable {V W : Type*} {π α β : Perm ι} {f : ι → V} {g : ι → W}

def start (f : ι → V) (g : ι → W) : ι ⊕ ι → V ⊕ W := Sum.map f g

def routeLaw (π : Perm ι) (f : ι → V) (g : ι → W) (τ : Perm (ι ⊕ ι)) : ℝ :=
  avg (shuffle f) fun α => avg (shuffle g) fun β => mark (τ = doubled π α β)

lemma route_eval (π : Perm ι) (f : ι → V) (g : ι → W) (h : Perm (ι ⊕ ι) → ℝ) :
    avg (routeLaw π f g) h =
      avg (shuffle f) fun α => avg (shuffle g) fun β => h (doubled π α β) := by
  have hh (τ : Perm (ι ⊕ ι)) : routeLaw π f g τ * h τ =
      avg (shuffle f) fun α => avg (shuffle g) fun β => mark (τ = doubled π α β) * h τ := by
    simp_rw [avg_right]
    rfl
  rw [avg]
  simp_rw [hh]
  rw [← avg_sum (shuffle f)]
  have hu (α : Perm ι) :
      ∑ τ, avg (shuffle g) (fun β => mark (τ = doubled π α β) * h τ) =
      avg (shuffle g) (fun β => h (doubled π α β)) := by
    rw [← avg_sum (shuffle g)]
    simp [mark,ite_mul]
  simp_rw [hu]

lemma route_unit (π : Perm ι) (f : ι → V) (g : ι → W) : UnitLaw (routeLaw π f g) := by
  refine ⟨fun τ => (shuffle_unit f).nonneg fun α =>
    (shuffle_unit g).nonneg fun β => mark_nn _,?_⟩
  have hh := route_eval π f g (fun _ => 1)
  simp only [(shuffle_unit g).const,(shuffle_unit f).const] at hh
  simpa [avg] using hh

lemma route_fixed (π : Perm ι) (f : ι → V) (g : ι → W) :
    Fixed (start f g) (routeLaw π f g) (doubled π 1 1) := by
  intro τ h t
  by_contra he
  apply h
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases hα : Keeps f α
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun β _ => ?_)
    by_cases hβ : Keeps g β
    · apply mul_eq_zero_of_right
      refine mark_false fun e => he ?_
      rw [e]
      cases t <;> simp [start,hα _,hβ _]
    · rw [shuffle,mark_false hβ,zero_div,zero_mul]
  · rw [shuffle,mark_false hα,zero_div,zero_mul]

end Bulk.Route
