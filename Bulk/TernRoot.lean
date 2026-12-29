module

public import Bulk.GulfReady

/-! # Dyadic cycle size between one and two eighth roots of the inverse temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tern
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

open Brook (zed)
open Sound (seamRate)
variable {c₀ z₀ w₀ τ η₀ : ℝ}

open Channel (Scale dilute)
open Gulf (Ready Small premium amount)
open Sound (seamRate)
variable {P : Scale ρ} {J w₁ w₂ Z₀ : ℝ}

def root (P : Scale ρ) := √(√(√P.time))

lemma root_pos (P : Scale ρ) : 0 < root P := by
  have := P.time_pos
  unfold root
  positivity

lemma fourth (P : Scale ρ) : root P ^ 4 = √P.time := by
  unfold root
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

lemma eighth (P : Scale ρ) : root P ^ 8 = P.time := by
  rw [show (8:ℕ)=4*2 by rfl,pow_mul,fourth,Real.sq_sqrt P.time_pos.le]

lemma sandwich (P : Scale ρ) :
    √critical ≤ √P.d * root P^6 ∧ √P.d * root P^6 ≤ √ρ := by
  have hx := root_pos P
  have he : √P.d * root P^6 = √(P.d*(√P.time)^3) := by
    rw [← fourth,← pow_mul,show 4*3=6*2 by rfl,pow_mul,Real.sqrt_mul P.pos.le,
      Real.sqrt_sq (by positivity)]
  rw [he]
  exact ⟨Real.sqrt_le_sqrt P.lower,Real.sqrt_le_sqrt P.upper⟩

lemma large_root (ρ : ℝ) : Tendsto (@root ρ) (dilute ρ) atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (Channel.large_time ρ)))

lemma length_bound (hk : k*P.ratio ≤ 2*K) :
    k ≤ (2*K/critical) * root P^4 := by
  rw [fourth,div_mul_eq_mul_div,le_div_iff₀ critical_pos]
  refine (mul_le_mul_of_nonneg_left P.ratio_lower (Nat.cast_nonneg k)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)

lemma dyadic (hw : 12 ≤ root P) :
    ∃ i : ℕ, 6 ≤ 2^i ∧ root P ≤ ((2*2^i:ℕ):ℝ) ∧ ((2*2^i:ℕ):ℝ) ≤ 2*root P := by
  obtain ⟨i,h₁,h₂⟩ := exists_nat_pow_near (show 1 ≤ root P by linarith)
    (one_lt_two : (1:ℝ)<2)
  rw [pow_succ] at h₂
  refine ⟨i,?_,?_,?_⟩
  · exact_mod_cast (show (6:ℝ) ≤ 2^i by linarith)
  · push_cast;linarith
  · push_cast;linarith

lemma enough (hm : root P ≤ m) (hw : ((7:ℕ)!:ℝ) ≤ √critical*root P) :
    Real.exp (-(m:ℝ)) ≤ √P.d := by
  have hx := root_pos P
  have hd := P.pos
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((Real.pow_div_factorial_le_exp _
    hx.le 7).trans (Real.exp_le_exp.mpr hm)) (Real.sqrt_nonneg P.d))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,pow_succ,← mul_assoc]
  exact hw.trans (mul_le_mul_of_nonneg_right (sandwich P).1 hx.le)

lemma many (hK : 0 < K) (hm : (m:ℝ) ≤ 2*root P)
    (hk : k*P.ratio ≤ 2*K) :
    m*(k*√P.d) ≤ (2*(2*K/critical)*√ρ)/root P := by
  have hx := root_pos P
  have hp := critical_pos
  rw [le_div_iff₀ hx]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sandwich P).2
    (by positivity : 0 ≤ 2*(2*K/critical)))
  refine le_trans ?_ (le_of_eq (show (2*root P)*(((2*K/critical)*root P^4)*√P.d)*root P =
      2*(2*K/critical)*(√P.d*root P^6) by ring))
  gcongr
  exact length_bound hk

end Bulk.Tern
