module

public import Bulk.MastBound

/-! # Obtaining a tail for actual displacements by removing the auxiliary bits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pier
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Mast Wire Sail Classical
open BoseGas2D.Gas (orbit)
variable {P : Vec Space n} {π : Perm (Fin n)} {F : Space → Space → Prop}

def moved (k : ℕ) (F : Space → Space → Prop) (π : Perm (Fin n)) (P : Vec Space n) :=
  univ.filter fun i => k < (orbit π i).card ∧ F (P i) (P (path π i k))

def many (k : ℕ) (F : Space → Space → Prop) (x : ℝ) (π : Perm (Fin n)) (P : Vec Space n) :=
  Deck.flag (x ≤ (moved k F π P).card)

lemma caught (k : ℕ) (F : Space → Space → Prop) (π : Perm (Fin n))
    (P : Vec Space n) (U : Finset (Fin n)) :
    hits π k (moved k F π P) U ⊆ counted π k (fun i j => F (P i) (P j)) U := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
  exact mem_filter.mpr ⟨h₂,(mem_filter.mp h₁).2.2⟩

lemma average (h : x ≤ (moved k F π P).card) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hk : k*α ≤ 1/2) :
    1 ≤ Real.exp (-(x*α/8)) + chance (markWeight α)
      (fun U => ⌈x*α/8⌉₊ ≤ (counted π k (fun i j => F (P i) (P j)) U).card) := by
  let S := moved k F π P
  have hl (i) (hi : i ∈ S) : k < (orbit π i).card := (mem_filter.mp hi).2.1
  have ht := (Sail.tail hl ha ha' hk (x*α/8)).trans
    (Real.exp_le_exp.mpr (show x*α/8-S.card*α/4 ≤ -(x*α/8) by
      unfold S;linarith [mul_le_mul_of_nonneg_right h ha]))
  have hw := law (ι:=Fin n) ha ha'
  refine le_trans ?_ (add_le_add ht le_rfl)
  unfold chance
  rw [← avg_add,← hw.const 1]
  refine hw.mono fun U => ?_
  by_cases he : ((hits π k S U).card:ℝ) < x*α/8
  · rw [mark_true he];exact le_add_of_nonneg_right (mark_nn _)
  have he' := (Nat.ceil_le.mpr (not_lt.mp he)).trans (card_le_card (caught k F π P U))
  rw [mark_true he'];exact le_add_of_nonneg_left (mark_nn _)

lemma remove (ha : 0 ≤ α) (ha' : α ≤ 1) (hk : k*α ≤ 1/2)
    (F : Space → Space → Prop) (x : ℝ) (π : Perm (Fin n)) (P : Vec Space n) :
    many k F x π P ≤ fac (-(x*α/8))*1 + Keel.tail α k ⌈x*α/8⌉₊ F π P := by
  unfold many Deck.flag
  split
  · rename_i h
    have hh := ENNReal.ofReal_le_ofReal (average h ha ha' hk)
    rw [ENNReal.ofReal_one,ENNReal.ofReal_add (Real.exp_pos _).le
      ((law ha ha').chance_nn _)] at hh
    rw [mul_one]
    exact hh
  exact zero_le

end Bulk.Pier
