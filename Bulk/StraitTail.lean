module

public import Bulk.StraitCount

/-! # Paying for truncation by a free open-path comparison -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Strait
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R H c δ θ C ε α η K I B M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

open Fairway (take ids others due)
open BoseGas2D.Gas.Tag (mapped card_block)
variable {A : ℕ} {D : Paths (i+1) j} {X₀ : Paths k j}

lemma tail (hH : 0 < H) (hx : x ≤ b) :
    ENNReal.ofReal x ≤ clip H x + ENNReal.ofReal (4/H)*fac b := by
  by_cases h : x ≤ H
  · rw [clip,min_eq_right (ENNReal.ofReal_le_ofReal h)]
    exact le_self_add
  refine le_trans ?_ (le_add_self)
  have ht : 0 ≤ x/2 := by linarith
  have he := pow_le_pow_left₀ ht (show x/2 ≤ Real.exp (x/2) by
    linarith [Real.add_one_le_exp (x/2)]) 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at he
  rw [fac,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hH]
  nlinarith [Real.exp_le_exp.mpr hx]

def bare (k j : ℕ) := fun (_ : Paths k j) (_ : Space) => (1 : ℝ≥0∞)

lemma per_left (G : Model (Leg j)) (hk : q ≤ k) (hH : 0 < H)
    (π : Perm ι) (i : ι) (X : ι → Leg j) :
    ∑ a : Fin k, each G k π (path π i a.val) X ≤ left G q k H _ π i X +
      ENNReal.ofReal (4/H)*Fairway.lift G (bare k j) π i X := by
  by_cases h : k < (orbit π i).card
  · simp only [left,Fairway.lift,bare,h,↓reduceIte,mul_one]
    refine (each_le G hk h X).trans (tail hH ?_)
    rw [debt_eq G h,Fairway.due]
    refine (sub_le_self _ (sum_nonneg fun w _ => ?_)).trans
      (le_add_of_nonneg_left (pairSum_nonneg G.pos _))
    rw [Shore.score];split
    · exact field_nn ..
    exact le_rfl
  have he (a : Fin k) (w : ι) : ¬Marina.Apart π k (path π i a.val) w := by
    intro ha
    have := ha.1
    rw [same] at this;contradiction
  simp [each,flag,he]

lemma part_left (G : Model (Leg j)) (hk : q ≤ k) (hH : 0 < H) (n : ℕ) :
    k * part G n (Marina.contact G k) ≤ part G n (charge (left G q k H) _) +
      ENNReal.ofReal (4/H)*part G n (Fairway.charge G (bare k j)) := by
  have hm (π : Perm (Fin n)) : Measurable (charge (left G q k H) _ π) :=
    measurable_fun_sum _ fun _ _ => (lawful_left G q k H).meas _ _
  rw [part_mul _ _ _ (ENNReal.natCast_ne_top _),part_mul _ _ _ ENNReal.ofReal_ne_top,
    ← part_add _ _ _ _ hm]
  refine part_mono G fun π X => ?_
  have he : Marina.contact G k π X = ∑ i, each G k π i X := rfl
  rw [he,← counting π,charge,Fairway.charge,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => per_left G hk hH π i X

end Bulk.Strait
