module

public import Bulk.SailMoment
public import Bulk.SailPerm

/-! # Two lower tails for starts and ends on specified long-cycle labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

lemma tail (h : ∀ i ∈ S, k < (orbit π i).card)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hk : k*α ≤ 1/2) (x : ℝ) :
    chance (markWeight α) (fun U => (hits π k S U).card < x) ≤
      Real.exp (x-S.card*α/4) := by
  rw [sub_eq_add_neg,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment h ha ha' hk) (Real.exp_pos _).le)
  rw [chance,← avg_left]
  refine (law ha ha').mono fun U => ?_
  by_cases he : ((hits π k S U).card:ℝ) < x
  · rw [mark_true he,decay,← Real.exp_add,← Real.exp_zero,Real.exp_le_exp]
    linarith
  rw [mark_false he]
  unfold decay;positivity

def arrivals (π : Perm ι) (k : ℕ) (U : Finset ι) :=
  (starts π k U).map (π^k).toEmbedding

lemma arrival_stable (h : Fixed σ (starts π k U)) (hk : 0 < k) :
    arrivals (π*σ) k U = arrivals π k U := by
  simp only [arrivals,map_eq_image]
  exact ends h hk

lemma cycle (π : Perm ι) (k : ℕ) (l : ι) : π.SameCycle l (path π l k) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih => rw [step,Perm.sameCycle_apply_right];exact ih

lemma long_before (h : ∀ i ∈ S, k < (orbit π i).card) :
    ∀ l ∈ S.map (π^k).symm.toEmbedding, k < (orbit π l).card := by
  intro l hl
  obtain ⟨i,hi,he⟩ := mem_map.mp hl
  have he' : path π l k = i := by rw [← he];simp [path]
  have hs : π.SameCycle l i := he' ▸ cycle π k l
  rw [← Tag.orbit_eq ((BoseGas2D.Gas.Tag.mem _ _ _).mpr hs)]
  exact h i hi

lemma arriving (π : Perm ι) (k : ℕ) (S U : Finset ι) :
    (hits π k (S.map (π^k).symm.toEmbedding) U).card = (S ∩ arrivals π k U).card := by
  rw [← card_map (π^k).toEmbedding]
  congr 1
  ext i
  simp [arrivals,hits,mem_map]

lemma tail_end (h : ∀ i ∈ S, k < (orbit π i).card)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hk : k*α ≤ 1/2) (x : ℝ) :
    chance (markWeight α) (fun U => (S ∩ arrivals π k U).card < x) ≤
      Real.exp (x-S.card*α/4) := by
  simpa only [arriving,card_map] using tail (long_before h) ha ha' hk x

end Bulk.Sail
