module

public import Bulk.LawsBlock
public import Bulk.OrderTest

/-! # Conditional decomposition of the full ranked sequence by its tagged cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

open Flock
open Ewens (flat flat_unit)

variable {i : Fin n} {C : Finset (Fin n)} {π : Perm (Fin n)}
    {e : Fin m ↪ Fin n} {σ : Perm (Fin m)}

lemma peel_cycle (he : Outside C e) (hp : orbit π i = C) (hr : Reads π e σ)
    (hm : m = n-C.card) :
    ranked π = rank (front (1-(m:ℝ)/n) (ranked σ)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Fin.pos i
  have hk : C.card ≤ n := by simpa using card_le_univ C
  have ht : mass (orbit π) C = 1-(m:ℝ)/n := by
    rw [← hp,mass_cycle,hp,Fintype.card_fin,hm,Nat.cast_sub hk,sub_div,div_self hn.ne']
    ring
  have h1 (D : Finset (Fin m)) : mass (orbit π) (lift e D) =
      (1 - mass (orbit π) C) * mass (orbit σ) D := by
    rw [ht,sub_sub_cancel]
    have h := outside_mass he hp hr D
    rw [Fintype.card_fin] at h;exact h
  have hu (D : Finset (Fin n)) (hd : 0 < mass (orbit π) D) (hne : D ≠ C) :
      ∃ Y, lift e Y = D := by
    obtain ⟨j,hj⟩ := outside_cover he hp hr _ hd hne
    exact ⟨orbit σ j,hj⟩
  unfold ranked
  rw [← ht]
  exact prepend (cell_mass _) (cell_mass _) C (lift e) (outside_not he hp) h1 hu

lemma shuffle (he : Outside C e) (hp : orbit π i = C) (hm : m = n-C.card)
    (F : (ℕ → ℝ) → ℝ) :
    avg (flat (Perm (Fin m))) (fun τ => F (ranked (turn e.injective τ * π))) =
    uniform m (shrink F (1-(m:ℝ)/n)) := by
  obtain ⟨σ,hσ⟩ := order_exists π e.injective
  have ht (τ : Perm (Fin m)) := peel_cycle he ((he.orbit_iff τ).mpr hp) (hσ.turn e.injective τ) hm
  simp only [ht,avg,flat,← mul_sum,uniform,shrink]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulRight σ)
    (fun τ => F (rank (front (1-(m:ℝ)/n) (ranked τ)))))

end Bulk.PD
