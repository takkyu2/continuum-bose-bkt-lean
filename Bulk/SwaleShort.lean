module

public import Bulk.SwaleLong

/-! # Paying for the short neighbours of an insertion -/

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

structure Admissible (F : Obs (Leg j)) (q l : ℕ) (x τ : ℝ) : Prop where
  legal : Legal F
  short : ∀ {n i : ℕ}, i < q → ∀ (π : Perm (Fin n)) (X : Paths n j) (Z : Paths (i+1) j),
    F _ (sumCongr (finRotate (i+1)) π) (Sum.elim Z X) ≤ fac x * F _ π X
  long : ∀ {n : ℕ} (π : Perm (Fin n)) (X : Paths n j) (Z : Paths (l+1) j),
    fac (τ*(l+1:ℕ)) * F _ π X ≤ F _ (sumCongr (finRotate (l+1)) π) (Sum.elim Z X)

def down (F : Obs (Leg j)) (g : Leg j → ℝ) : Obs (Leg j) :=
  fun ι _ _ π X => F ι π X * fac (-amt g X)

lemma down_legal (hF : Legal F₀) (hg : Measurable g) : Legal (down F₀ g) where
  meas π := (hF.meas π).mul (fac_meas.comp (amt_meas hg _).neg)
  symm := by
    intro ι κ _ _ _ _ e π Y
    rw [down,down,hF.symm,amt,← Equiv.sum_comp e]
    rfl

def due (G : Model (Leg j)) (F : Obs (Leg j)) (g : Leg j → ℝ) (q : ℕ)
    (x : ℝ) : Obs (Leg j) :=
  fun ι _ _ π X => F ι π X * fac (-(fee G q g * Real.exp x) - tally q g π X)

lemma repay (G : Model (Leg j)) (hF : Admissible F₀ q l x τ)
    (hg : Measurable g) (hg' : ∀ z, 0 ≤ g z) (hp : price G q g 0 ≤ ENNReal.ofReal (fee G q g))
    (N : ℕ) : total G N (due G F₀ g q x) ≤ total G N (down F₀ g) := by
  have ha : ∀ n ≤ N, ∀ i < q, n+i < N → ∀ (π : Perm (Fin n)) X Z,
      refund (down F₀ g) g 0 i π X Z ≤ fac x * down F₀ g _ π X := by
    intro n _ i hi _ π X Z
    rw [refund,down,down,Strait.amt_join,show amt (0 : Leg j → ℝ) Z = 0 by simp [amt],add_zero]
    refine (mul_le_mul_right (mul_le_mul_left (hF.short hi π X Z) _) _).trans_eq ?_
    rw [mul_left_comm,fac_mul,show amt g Z + -(amt g Z + amt g X) = -amt g X by ring,
      mul_assoc]
  have he := refund_bound G hg hg' (down_legal hF.legal hg) q N hp ha ENNReal.toReal_nonneg
  rw [fac_shift] at he
  refine le_trans ?_ he
  rw [total_mul _ _ _ (fac_fin _)]
  refine total_mono fun n _ π X => le_of_eq ?_
  rw [due,raised,down,tally_eq,mul_assoc,fac_mul,mul_left_comm (fac _),fac_mul]
  congr 2
  ring

end Bulk.Swale
