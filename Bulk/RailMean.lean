module

public import Bulk.RailFiber

/-! # Conditional averaging over the compatible endpoint permutations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}


omit [NeZero k]

def average (D : Board ι k) (π : Perm ι) (c : ι → Paint) (a : ι → Bool)
    (F : Perm ι → ℝ≥0∞) :=
  ((fiber D π c a).card:ℝ≥0∞)⁻¹ * ∑ σ ∈ fiber D π c a, F σ

def exchange (D : Board ι k) (r : ℝ) (π σ : Perm ι) (c : ι → Paint) (a : ι → Bool) :=
  if σ ∈ fiber D π c a then mass D r π c a * ((fiber D π c a).card:ℝ≥0∞)⁻¹ else 0

lemma Bounded.reverse (h : Bounded D r) :
    exchange D r π σ c a = exchange D r σ π c a := by
  by_cases hx : Allow D π c a ∧ Allow D σ c a ∧ Same c π σ
  · obtain ⟨he,hf,hg⟩ := hx
    rw [exchange,exchange,ite_eq_left (in_fiber.mpr ⟨hg,hf⟩),
      ite_eq_left (in_fiber.mpr ⟨fun i hi => (hg i hi).symm,he⟩),same_fiber hg,
      h.equal_mass he hf hg]
  have zero {π σ : Perm ι} (hn : ¬(Allow D π c a ∧ Allow D σ c a ∧ Same c π σ)) :
      exchange D r π σ c a = 0 := by
    rw [exchange]
    split
    · rename_i hs
      obtain ⟨h₁,h₂⟩ := in_fiber.mp hs
      exact mul_eq_zero_of_left (Classical.byContradiction fun hu => hn ⟨allowed hu,h₂,h₁⟩) _
    rfl
  rw [zero hx,zero (fun h => hx ⟨h.2.1,h.1,fun i hi => (h.2.2 i hi).symm⟩)]

lemma marginal (D : Board ι k) (r : ℝ) (π : Perm ι) (c : ι → Paint) (a : ι → Bool) :
    ∑ σ, exchange D r π σ c a = mass D r π c a := by
  by_cases hh : mass D r π c a = 0
  · simp [exchange,hh]
  have hp := card_pos.mpr (show (fiber D π c a).Nonempty from ⟨π,own (allowed hh)⟩)
  rw [show ∑ σ, exchange D r π σ c a =
    ∑ _σ ∈ fiber D π c a, mass D r π c a * ((fiber D π c a).card:ℝ≥0∞)⁻¹ by
      simp only [exchange,← sum_filter,filter_mem_eq_inter,univ_inter],sum_const,nsmul_eq_mul,mul_left_comm,
      ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _),mul_one]

end Bulk.Rail
