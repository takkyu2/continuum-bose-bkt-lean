module

public import Bulk.TernHeight

/-! # Constants fixed before the density and the volume -/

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

def minimum (I K : ℝ) := premium*Real.exp (-(3*I*(2*K)))

lemma minimum_pos (I K : ℝ) : 0 < minimum I K := mul_pos Gulf.premium_pos (Real.exp_pos _)

structure Policy (I H K A B D M δ α : ℝ) : Prop where
  strength : 0 < I
  range : 0 < H
  length : 1 ≤ K
  radius : 1 ≤ A
  big : 4*H ≤ A
  excursion : 4*(D*√(2*K)) ≤ A
  cutoff : 1 ≤ D
  tail : Canal.rate D ≤ minimum I K/2
  regular : 1 ≤ M
  height : heightVolume A ≤ M
  mass : 1 ≤ M*(Fjord.share*minimum I K)^4
  coefficient : 1 ≤ B
  outer : exterior K M I ≤ B
  short : 0 < δ
  reserve : (Real.exp (4*I*δ)-1)*(4*K*I) ≤ 1
  tilt : 0 < α
  left : α ≤ I
  right : 2*K*α ≤ 1

lemma constants (hI : 0 < I) (hH : 0 < H) (hK : 1 ≤ K) (J : ℝ) :
    ∃ A B D M δ α, J ≤ A ∧ Policy I H K A B D M δ α := by
  have h := minimum_pos I K
  have hK' := one_pos.trans_le hK
  obtain ⟨D,hD,hr⟩ := Canal.small (half_pos h)
  let A := max (max 1 J) (max (4*H) (4*(D*√(2*K))))
  let W := (Fjord.share*minimum I K)^4
  have hw : 0 < W := pow_pos (mul_pos Fjord.share_pos h) _
  let M := max 1 (max (heightVolume A) (1/W))
  let B := max 1 (exterior K M I)
  let δ := Real.log (1+1/(4*K*I))/(4*I)
  have h₁ : 1 < 1+1/(4*K*I) := lt_add_of_pos_right _ (by positivity)
  let α := min I (1/(2*K))
  refine ⟨A,B,D,M,δ,α,(le_max_right _ _).trans (le_max_left _ _),
    hI,hH,hK,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _),
    hD,hr,le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (div_le_iff₀ hw).mp ((le_max_right _ _).trans (le_max_right _ _)),
    le_max_left _ _,le_max_right _ _,div_pos (Real.log_pos h₁) (by positivity),?_,
    lt_min hI (by positivity),min_le_left _ _,?_⟩
  · unfold δ
    rw [mul_div_cancel₀ _ (by positivity),Real.exp_log (by positivity),add_sub_cancel_left,
      div_mul_cancel₀ _ (by positivity)]
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*K)).mp (min_le_right _ _)

lemma Policy.pay (p : Policy I H K A B D M δ α) (hk : k*P.ratio ≤ 2*K)
    (hx : a₀ ≤ P.peak I) : minimum I K ≤ amount a₀ k := by
  have hi := p.strength
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) Gulf.premium_pos.le
  rw [Channel.Scale.peak_eq] at hx
  refine (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg k)).trans ?_
  rw [mul_assoc,mul_comm P.ratio]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

lemma Policy.reserved (p : Policy I H K A B D M δ α) (hk : k*P.ratio ≤ 2*K)
    (hq : q*P.ratio ≤ δ) :
    (Real.exp (4*I*P.ratio*q)-1)*(k*(2*P.d*(P.time*I))) ≤ 1 := by
  have hi := p.strength
  have ht := P.time_pos
  have hd := P.pos
  have hu := P.ratio_pos
  refine le_trans ?_ p.reserve
  refine mul_le_mul (sub_le_sub ?_ le_rfl) ?_ (by positivity)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) p.short.le)))
  · rw [Real.exp_le_exp,mul_assoc,mul_comm P.ratio]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  · have he := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2*I)
    rw [Channel.Scale.ratio] at he
    linarith

lemma Policy.slack (p : Policy I H K A B D M δ α) (hk : k*P.ratio ≤ 2*K) (a₀ : ℝ) :
    (a₀-(a₀-2*(α*P.ratio)))*k ≤ 2 := by
  linarith only [p.right,mul_le_mul_of_nonneg_right hk p.tilt.le]

end Bulk.Tern
