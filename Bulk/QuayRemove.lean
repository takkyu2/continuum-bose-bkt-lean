module

public import Bulk.QuayControl

/-! # Removing the auxiliary marks while retaining every time slice -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quay
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold
open Harbor Filter Topology
open Anchor Mast Cane
open BoseGas2D.Gas (orbit)
variable {u B y D : ℝ}
variable {π : Perm (Fin n)}

def mobile (L R s : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n)) (Y : Paths n j) :=
  univ.filter fun i => k+1 < (orbit π i).card ∧ bad L R s O k π Y i (path π i (k+1))

def many (L R s : ℝ) (O : Fin m → Space) (k : ℕ) (x : ℝ) (π : Perm (Fin n)) (Y : Paths n j) :=
  Deck.flag (x ≤ (mobile L R s O k π Y).card)

lemma caught (L R s : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n))
    (Y : Paths n j) (U : Finset (Fin n)) :
    hits π (k+1) (mobile L R s O k π Y) U ⊆ counted π (k+1) (bad L R s O k π Y) U := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
  exact mem_filter.mpr ⟨h₂,(mem_filter.mp h₁).2.2⟩

lemma average (h : x ≤ (mobile L R s O k π Y).card) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hk : (k+1:ℕ)*α ≤ 1/2) :
    1 ≤ Real.exp (-(x*α/8)) + chance (markWeight α)
      (fun U => ⌈x*α/8⌉₊ ≤ (counted π (k+1) (bad L R s O k π Y) U).card) := by
  let S := mobile L R s O k π Y
  have hl (i) (hi : i ∈ S) : k+1 < (orbit π i).card := (mem_filter.mp hi).2.1
  have ht := (Sail.tail hl ha ha' hk (x*α/8)).trans
    (Real.exp_le_exp.mpr (show x*α/8-S.card*α/4 ≤ -(x*α/8) by
      unfold S;linarith [mul_le_mul_of_nonneg_right h ha]))
  have hw := law (ι:=Fin n) ha ha'
  refine le_trans ?_ (add_le_add ht le_rfl)
  unfold chance
  rw [← avg_add,← hw.const 1]
  refine hw.mono fun U => ?_
  by_cases he : ((hits π (k+1) S U).card:ℝ) < x*α/8
  · rw [mark_true he];exact le_add_of_nonneg_right (mark_nn _)
  have he' := (Nat.ceil_le.mpr (not_lt.mp he)).trans (card_le_card (caught L R s O k π Y U))
  rw [mark_true he'];exact le_add_of_nonneg_left (mark_nn _)

lemma remove (ha : 0 ≤ α) (ha' : α ≤ 1) (hk : (k+1:ℕ)*α ≤ 1/2)
    (L R s : ℝ) (O : Fin m → Space) (x : ℝ) (π : Perm (Fin n)) (Y : Paths n j) :
    many L R s O k x π Y ≤ fac (-(x*α/8))*1 + Harbor.fee L R s α O k ⌈x*α/8⌉₊ π Y := by
  unfold many Deck.flag
  split
  · rename_i h
    have hh := ENNReal.ofReal_le_ofReal (average h ha ha' hk)
    rw [ENNReal.ofReal_one,ENNReal.ofReal_add (Real.exp_pos _).le
      ((law ha ha').chance_nn _)] at hh
    rw [mul_one]
    exact hh
  exact zero_le

end Bulk.Quay
