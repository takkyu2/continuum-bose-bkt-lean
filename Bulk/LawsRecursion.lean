module

public import Bulk.LawsPeel

/-! # Uniform permutation recursion by tagged complement size, including size zero -/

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

def step (n : ℕ) (F : (ℕ → ℝ) → ℝ) (j : ℕ) :=
  uniform j (shrink F (1-(j:ℝ)/n))

lemma condition (i : Fin n) (C : Finset (Fin n)) (F : (ℕ → ℝ) → ℝ) :
    avg (flat (Perm (Fin n))) (fun π => mark (orbit π i = C) * F (ranked π)) =
    avg (flat (Perm (Fin n))) (fun π => mark (orbit π i = C) * step n F (n-C.card)) := by
  have hs := outside_exists C
  rw [Fintype.card_fin] at hs
  obtain ⟨e,he⟩ := hs
  let m := n-C.card
  let G (π : Perm (Fin n)) := mark (orbit π i = C) * F (ranked π)
  let A (τ : Perm (Fin m)) (π : Perm (Fin n)) := G (turn e.injective τ * π)
  have h1 (τ : Perm (Fin m)) : avg (flat _) (A τ) = avg (flat _) G := by
    simp only [A,avg,flat,← mul_sum]
    exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft (turn e.injective τ)) G)
  have h2 (π : Perm (Fin n)) : avg (flat _) (fun τ => A τ π) =
      mark (orbit π i = C) * step n F m := by
    simp only [A,G,he.orbit_iff,avg_left]
    by_cases hp : orbit π i = C
    · rw [shuffle he hp rfl,step]
    rw [mark_false hp,zero_mul,zero_mul]
  have h := Ewens.interchange (flat _) (flat _) A
  simp_rw [h1,h2,(flat_unit _).const] at h
  exact h

lemma partition_avg (i : Fin n) (G : Perm (Fin n) → Finset (Fin n) → ℝ) :
    ∑ C, avg (flat (Perm (Fin n))) (fun π => mark (orbit π i = C) * G π C) =
    avg (flat (Perm (Fin n))) (fun π => G π (orbit π i)) := by
  rw [← avg_sum _ _ (fun C π => mark (orbit π i = C) * G π C)]
  refine sum_congr rfl fun π _ => ?_
  dsimp only
  rw [sum_eq_single_of_mem (orbit π i) (mem_univ _)
    (fun C _ hn => by rw [mark_false (Ne.symm hn),zero_mul]),mark_true rfl,one_mul]

theorem recurrence (hn : 0 < n) (F : (ℕ → ℝ) → ℝ) :
    (n:ℝ) * uniform n F = ∑ j ∈ range n, step n F j := by
  let i : Fin n := ⟨0,hn⟩
  have h := sum_congr (rfl : (univ : Finset (Finset (Fin n))) = univ)
    (fun C _ => condition i C F)
  rw [partition_avg i (fun π _ => F (ranked π)),
      partition_avg i (fun _ C => step n F (n-C.card))] at h
  rw [uniform,h,tag_law]

end Bulk.PD
