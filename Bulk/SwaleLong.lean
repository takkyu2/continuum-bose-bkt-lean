module

public import Bulk.GulfReady

/-! # The tally over long cycles and selection of their legs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Swale
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds
open Half hiding fraction
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Unfold
open BoseGas2D.Gas.LoopBounds (blocks blockKernel blockNext)
open Inshore (gas mesh)
open Fairway (kernel width)
open Strait (paid)
open Deck (flag)
open Classical
variable {G : Model (Leg j)} {P Q : Leg j} {X' : ι → Leg j} {Y' : Paths n j}
    {x' y' z' : Space} {f g' : Space → ℝ≥0∞}

open Anchor (apply₂)
open Canal (bridge)
variable {W W' : Paths (k+1) j → Space → ℝ≥0∞} {K₀ : Space → Space → ℝ≥0∞}

open Shoal (Inside)
open Lagoon (disk)
open Inward (duration)
open Metric (ball)
variable {ρ B₀ : ℝ}

open ChannelLoop (Source)
open Fjord (door gate size)
open Inward (duration_pos Guard potential potential_meas phase)
open Canal (chain)
open BoseGas2D.Gas.LoopBounds (lintegral_blocks lintegral_pi_succ lintegral_pi_zero)
variable {hm : Measurable (Function.uncurry W)} {F : Leg a → ℝ≥0∞}

open Sound (fraction localSource cross base)
open Shore (dens)
open BoseGas2D.Gas (pairSum_comp)
open BoseGas2D.Gas.LoopBounds (links_blocks)
variable {Z : Paths (l+1) j} {Y₀ : Paths p j} {γ e a₀ : ℝ}

open Strait (Lawful Root view charge)
open Shore (dens_meas)
variable {f₀ g₀ : Leg j → ℝ} {F₀ U₀ : Obs (Leg j)} {τ σ₀ : ℝ}
    {π₀ : Perm ι} {W₀ : Finset ι}

def score (q : ℕ) (f : Leg j → ℝ) (π : Perm ι) (i : ι) (X : ι → Leg j) :=
  if q < (orbit π i).card then f (X i) else 0

def tally (q : ℕ) (f : Leg j → ℝ) (π : Perm ι) (X : ι → Leg j) := ∑ i, score q f π i X

omit [DecidableEq ι] in
lemma tally_nn (hf : ∀ P, 0 ≤ f₀ P) (q : ℕ) (π : Perm ι) (X : ι → Leg j) :
    0 ≤ tally q f₀ π X := by
  refine sum_nonneg fun i _ => ?_
  unfold score;split;exact hf _;exact le_rfl

omit [DecidableEq ι] in
lemma tally_eq (q : ℕ) (f : Leg j → ℝ) (π : Perm ι) (X : ι → Leg j) :
    tally q f π X = amt f X - Shore.total q f π X := by
  rw [eq_sub_iff_add_eq,tally,Shore.total,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [score,Shore.score];split <;>rename_i h
  · rw [ite_eq_right (not_le.mpr h),add_zero]
  rw [ite_eq_left (le_of_not_gt h),zero_add]

lemma tally_map (q : ℕ) (f : Leg j → ℝ) (e : ι ≃ κ) (π : Perm ι) (Y : κ → Leg j) :
    tally q f (e.permCongr π) Y = tally q f π (Y ∘ e) := by
  rw [tally_eq,tally_eq,Shore.total_map,amt,← Equiv.sum_comp e]
  rfl

lemma tally_meas (hf : Measurable f₀) (q : ℕ) (π : Perm ι) :
    Measurable (tally q f₀ π) := by
  change Measurable fun X => tally q f₀ π X
  simp_rw [tally_eq]
  exact (amt_meas hf _).sub (Shore.total_meas hf _ _)

omit [DecidableEq ι] in
lemma tally_join (q : ℕ) (f : Leg j → ℝ) (Z : Paths (l+1) j) (π : Perm ι) (X : ι → Leg j) :
    tally q f (sumCongr (finRotate (l+1)) π) (Sum.elim Z X) =
      (if l+1 ≤ q then 0 else amt f Z) + tally q f π X := by
  rw [tally_eq,tally_eq,Strait.amt_join,Strait.short_join]
  split <;>ring

omit [DecidableEq ι] in
lemma selected (q : ℕ) (π : Perm ι) (X : ι → Leg j) :
    ∃ p : ℕ, ∃ Y : Paths p j, ∀ f : Leg j → ℝ, amt f Y = tally q f π X := by
  let S := univ.filter (fun i => q < (orbit π i).card)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card,fun i => X (e i),fun f => ?_⟩
  rw [tally,show (∑ i, score q f π i X) = ∑ i ∈ S, f (X i) by simp [S,sum_filter,score]]
  conv_rhs => rw [← Finset.sum_attach]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

omit [DecidableEq ι] in
lemma tally_interaction (G : Model (Leg j)) (π : Perm ι) (q l : ℕ) :
    Measurable fun u : (ι → Leg j) × Paths (l+1) j =>
      tally q (field G u.2) π u.1 := by
  unfold tally
  refine measurable_fun_sum _ fun i _ => ?_
  unfold score;split
  · exact (apply₂ (show Measurable (Function.uncurry
      (fun Z : Paths (l+1) j => field G Z)) by
        unfold Function.uncurry field
        refine measurable_fun_sum _ fun w _ => ?_
        exact apply₂ G.pair (by fun_prop) (by fun_prop))
      measurable_snd ((measurable_pi_apply i).comp measurable_fst))
  exact measurable_const

end Bulk.Swale
