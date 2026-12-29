module

public import Bulk.CapeVisits

/-! # Absorption of the polynomial loss at a single ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cape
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

variable {u₀ : ℕ → ℝ} {f₁ : Fin m → Leg j → ℝ} {a₁ b₁ : ℝ}

open Swale (tilt suffix plain tally)
open Narrows (Interior slope)
open Channel (Scale dilute twice)
variable {P : Scale ρ} {X₀ Y₁ : ℕ → ℝ≥0∞} {h₀ γ₀ : ℝ}

open Cane (Separated)
open Sound (indicator)
open Spread (vol)
variable {Q₀ : Fin m → Space}

open Tern (root root_pos sandwich)

lemma square (P : Scale ρ) : √critical * root P^2 ≤ P.ratio/√P.d := by
  have hd := P.pos
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sandwich P).1
    (sq_nonneg _)) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Channel.Scale.ratio,← Tern.eighth,show P.d * root P^8 =
    (√P.d)^2 * root P^8 by rw [Real.sq_sqrt hd.le]]
  ring

lemma large (ρ : ℝ) : Tendsto (fun P : Scale ρ => P.ratio/√P.d) (dilute ρ) atTop :=
  tendsto_atTop_mono square (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
    (Tern.large_root ρ)).const_mul_atTop (Real.sqrt_pos.mpr critical_pos))

lemma bounds (ρ : ℝ) (hα : 0 < α) (hB : 0 < B) :
    ∀ᶠ P : Scale ρ in dilute ρ,
      8*(B*√P.d) ≤ α*P.ratio ∧
      8 ≤ α*P.ratio * Real.exp (Swale.cutoff (α*P.ratio) (B*√P.d) 1/2) := by
  let D := (α/(16*B))*√critical
  have hc := critical_pos
  have hD : 0 < D := by unfold D; positivity
  have h := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
    (Tern.large_root ρ)).const_mul_atTop (by positivity : 0 < α*critical*D^3/↑(3!))
  filter_upwards [h.eventually (eventually_ge_atTop 8),
    (large ρ).eventually (eventually_ge_atTop (8*B/α))] with P he hh
  have hd := P.pos
  have hx := P.ratio_pos
  have hw := root_pos P
  refine ⟨?_,?_⟩
  · rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ hα] at hh
    linarith
  have hr : D*root P^2 ≤ Swale.cutoff (α*P.ratio) (B*√P.d) 1/2 := by
    rw [show D*root P^2 = α/(16*B)*(√critical * root P^2) by unfold D;ring]
    refine (mul_le_mul_of_nonneg_left (square P) (by positivity : 0 ≤ α/(16*B))).trans_eq ?_
    unfold Swale.cutoff
    push_cast;ring
  have hu := P.ratio_lower
  rw [← Tern.fourth] at hu
  calc
    _ ≤ α*critical*D^3/↑(3!) * root P^2 := he
    _ ≤ α*(P.ratio*root P^4)*D^3/↑(3!) * root P^2 := by gcongr
    _ = α*P.ratio*((D*root P^2)^3/↑(3!)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.pow_div_factorial_le_exp _ (by positivity) 3).trans
      (Real.exp_le_exp.mpr hr)) (by positivity)

end Bulk.Cape
