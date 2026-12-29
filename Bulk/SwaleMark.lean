module

public import Bulk.SwaleShort

/-! # Observables with a marked long label -/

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

def marked (F : Obs (Leg j)) (q : ℕ) (f : Leg j → ℝ) : Root (Leg j) :=
  fun ι _ _ π i X => F ι π X * ENNReal.ofReal (score q f π i X)

def seated (F : Obs (Leg j)) (q : ℕ) (f : Leg j → ℝ) : Obs (Leg j) :=
  fun ι _ _ π X => F ι π X * ENNReal.ofReal (tally q f π X)

lemma marked_law (hF : Legal F₀) (hf : Measurable f₀) (q : ℕ) :
    Lawful (marked F₀ q f₀) where
  meas := by
    intro ι _ _ π i
    change Measurable fun X => F₀ _ π X * ENNReal.ofReal (score q f₀ π i X)
    unfold score;split
    · exact (hF.meas π).mul ((hf.comp (measurable_pi_apply i)).ennreal_ofReal)
    exact (hF.meas π).mul measurable_const
  symm := by
    intro ι κ _ _ _ _ e π i Y
    rw [marked,marked,hF.symm,score,score,BoseGas2D.Gas.Tag.relabel,card_map]
    rfl

lemma seated_legal (hF : Legal F₀) (hf : Measurable f₀) (q : ℕ) :
    Legal (seated F₀ q f₀) where
  meas π := (hF.meas π).mul (tally_meas hf q π).ennreal_ofReal
  symm := by
    intro ι κ _ _ _ _ e π Y
    rw [seated,seated,hF.symm,tally_map]

lemma counts (F : Obs (Leg j)) (hf : ∀ z, 0 ≤ f₀ z) (q : ℕ) :
    charge (marked F q f₀) = seated F q f₀ := by
  funext ι _ _ π X
  simp only [charge,marked,seated,tally,← mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (f:=fun i => score q f₀ π i X) (by
    intro i _;unfold score;split;exact hf _;exact le_rfl)]

lemma book (G : Model (Leg j)) (F : Obs (Leg j)) (hf : ∀ z, 0 ≤ f₀ z) (q N : ℕ) :
    Strait.book G 0 N (marked F q f₀) = total G N (seated F q f₀) := by
  rw [Strait.book,counts F hf,total,show Icc 0 N = range (N+1) by ext;simp]

lemma add_long (G : Model (Leg j)) (hF : Admissible F₀ q l x τ) (hl : q < l+1)
    (Z : Paths (l+1) j) (f : Leg j → ℝ) (N : ℕ) :
    ENNReal.ofReal (f (Z 0)) * fac (τ*(l+1:ℕ)) * total G N (down F₀ (field G Z)) ≤
      total G N (view G (marked F₀ q f) 0 Z) := by
  rw [total_mul _ _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fac_fin _))]
  refine total_mono fun n _ π X => ?_
  simp only [view,zero_le,↓reduceIte,marked,score,BoseGas2D.Gas.Tag.card_block,hl,Sum.elim_inl,down]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_left (hF.long π X Z) _) _)
  exact le_of_eq (by ring)

end Bulk.Swale
