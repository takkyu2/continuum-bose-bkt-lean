module

public import Bulk.NetParameters

/-! # The best of finitely many cycle tests on a sample of routed wires -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

structure Panel (ι : Type*) where
  pay : Perm ι → Finset ι → ι → ℝ
  step : ∀ π A i, pay π A (π i) = pay π A i
  nn : ∀ π A i, 0 ≤ pay π A i
  le : ∀ π A i, pay π A i ≤ 1

namespace Panel

variable (U : Panel ι) (π : Perm ι)

def sum (S A : Finset ι) := ∑ i ∈ S, U.pay π A i

omit [DecidableEq ι] in
lemma pick (S : Finset ι) : ∃ A, ∀ B, U.sum π S B ≤ U.sum π S A := by
  obtain ⟨A,_,h⟩ := Finset.exists_max_image Finset.univ (U.sum π S) Finset.univ_nonempty
  exact ⟨A,fun B => h B (Finset.mem_univ _)⟩

def best (S : Finset ι) := (U.pick π S).choose
def score (S : Finset ι) := U.sum π S (U.best π S)
def rate (S : Finset ι) := U.score π S / S.card

omit [DecidableEq ι] in
lemma test (S : Perm ι → Finset ι) : CycleTest (fun σ => U.pay σ (U.best σ (S σ))) :=
  ⟨fun σ i => U.step σ _ i,fun σ i => by rw [abs_of_nonneg (U.nn _ _ _)]; exact U.le _ _ _⟩

omit [DecidableEq ι] in
lemma ge (S A : Finset ι) : (∑ i ∈ S, U.pay π A i) ≤ U.score π S :=
  (U.pick π S).choose_spec A

omit [DecidableEq ι] in
lemma score_nn (S : Finset ι) : 0 ≤ U.score π S :=
  Finset.sum_nonneg fun _ _ => U.nn _ _ _

omit [DecidableEq ι] in
lemma score_le (S : Finset ι) : U.score π S ≤ S.card :=
  (Finset.sum_le_sum fun _ _ => U.le π (U.best π S) _).trans (by simp)

omit [DecidableEq ι] in
lemma mono (h : R ⊆ T) : U.score π R ≤ U.score π T :=
  (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => U.nn _ _ _)).trans (U.ge π T _)

lemma gain (h : R ⊆ T) : U.score π T ≤ U.score π R + ((T.card:ℝ) - R.card) := by
  have he : (∑ i ∈ T \ R, U.pay π (U.best π T) i) +
      (∑ i ∈ R, U.pay π (U.best π T) i) = U.score π T := Finset.sum_sdiff h
  have hh := (U.ge π (T \ R) (U.best π T)).trans (U.score_le π _)
  rw [Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h)] at hh
  linarith only [hh,he,U.ge π R (U.best π T)]

omit [DecidableEq ι] in
lemma rate_nn (S : Finset ι) : 0 ≤ U.rate π S :=
  div_nonneg (U.score_nn _ _) (Nat.cast_nonneg _)

omit [DecidableEq ι] in
lemma rate_le (S : Finset ι) : U.rate π S ≤ 1 :=
  div_le_one_of_le₀ (U.score_le _ _) (Nat.cast_nonneg _)

omit [DecidableEq ι] in
lemma rate_mul (S : Finset ι) : U.rate π S * S.card = U.score π S := by
  unfold rate
  rcases (Nat.cast_nonneg S.card : (0:ℝ) ≤ _).eq_or_lt with e|e
  · rw [← e,mul_zero];linarith [U.score_nn π S,U.score_le π S]
  exact div_mul_cancel₀ _ e.ne'

lemma rate_gain (h : R ⊆ T) :
    U.rate π T - U.rate π R ≤ ((T.card:ℝ) - R.card) / T.card := by
  have hs : (R.card:ℝ) ≤ T.card := Nat.cast_le.mpr (Finset.card_le_card h)
  rcases (Nat.cast_nonneg T.card : (0:ℝ) ≤ _).eq_or_lt with he|he
  · rw [← he,div_zero,rate,← he,div_zero];linarith [U.rate_nn π R]
  rw [le_div_iff₀ he,sub_mul,rate_mul]
  have hl := mul_le_mul_of_nonneg_left hs (U.rate_nn π R)
  rw [rate_mul] at hl
  linarith [U.gain π h]

end Panel
end Bulk.Net
