module

public import Bulk.InwardClock
public import Bulk.InwardAge
public import Bulk.PackingSum

/-! # A single clock for all points at the same phase -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inward
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Space} {g : Ω' → Space}

def duration (h : ℝ) (j : ℕ) := ((j+1:ℕ):ℝ) * h

def phase (h : ℝ) (u : Fin (j+1)) := u.val*h

lemma duration_pos (hh : 0 < h) (j : ℕ) : 0 < duration h j := by unfold duration;positivity

lemma phase_nn (hh : 0 < h) (u : Fin (j+1)) : 0 ≤ phase h u := by unfold phase;positivity

lemma phase_le (hh : 0 < h) (u : Fin (j+1)) : phase h u ≤ duration h j :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast u.isLt.le) hh.le

lemma stamp (h : ℝ) (i : Fin n) (u : Fin (j+1)) :
    age (duration h j) (phase h u) i = clock h (finProdFinEquiv (i,u)) := by
  unfold age left ago clock duration phase
  simp only [finProdFinEquiv_apply_val,Nat.cast_add,Nat.cast_mul]
  congr 1 <;> ring

lemma phase_sum (h : ℝ) (n j : ℕ) (f : ℝ → ℝ) :
    (∑ u : Fin (j+1), ∑ i : Fin n, f (age (duration h j) (phase h u) i)) =
      ∑ i : Fin (n*(j+1)), f (clock h i) := by
  rw [Finset.sum_comm,← Fintype.sum_prod_type',← Equiv.sum_comp finProdFinEquiv]
  exact sum_congr rfl fun ⟨i,u⟩ _ => congrArg f (stamp h i u)

lemma phase_root (hh : 0 < h) (hh' : h ≤ 1) (n j : ℕ) :
    h * (∑ u : Fin (j+1), ∑ i : Fin n, root (age (duration h j) (phase h u) i)) ≤
      4*√(n*duration h j) := by
  rw [phase_sum,Finset.mul_sum]
  simpa only [Nat.cast_mul,mul_assoc,duration] using sum_root hh hh' (n*(j+1))

lemma phase_envelope (hh : 0 < h) (hh' : h ≤ 1/2) (n j : ℕ) :
    h * (∑ u : Fin (j+1), ∑ i : Fin n, envelope (age (duration h j) (phase h u) i)) ≤
      4/√(1/2) := by
  have he (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) : h * envelope t ≤ h * envelope s := by
    unfold envelope;gcongr
  rw [phase_sum,Finset.mul_sum]
  refine (sum_min hh (fun t => h * envelope t) (fun _ _ => by unfold envelope;positivity)
    he _).trans ?_
  have hs := Packing.sum_start hh (show (0:ℝ) < 1/2 by norm_num) (n*(j+1))
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hs) (by norm_num : (0:ℝ) ≤ 2)) ?_
  · refine sum_le_sum fun i _ => ?_
    unfold Packing.singular Packing.fromStart envelope
    gcongr h * (1 / (√?_)^3)
    linarith
  have h₀ : 0 ≤ 2 / √(((n*(j+1):ℕ):ℝ)*h+1/2) := by positivity
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith

end Bulk.Inward
