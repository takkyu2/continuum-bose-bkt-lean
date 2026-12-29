module

public import Bulk.CapeSums

/-! # Two error terms decaying at the same rate -/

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

lemma Peak.end_sum (w : Peak X₀ a₁ N (n+k)) (hi : N ≤ n)
    (hs : s ≤ a₁*(n-(N:ℝ))) :
    ENNReal.ofReal a₁ * ∑ i ∈ range k, X₀ (n+1+i) ≤ fac (-s)*X₀ N := by
  refine (w.after hi le_rfl).trans ?_
  rw [fac_shift,neg_neg]
  exact (mul_le_mul_left (fac_le.mpr hs) _).trans (w.decay hi (Nat.le_add_right _ _))

lemma Peak.errors (w : Peak X₀ a₁ N (n+k)) (hi : N ≤ n)
    (hs : s ≤ a₁*(n-(N:ℝ))) (hY : ∀ i ≤ n+k, Y₁ i ≤ 2*X₀ i)
    (h : U ≤ (∑ i ∈ range k, Y₁ (n+1+i)) + fac (-s)*∑ i ∈ range (n+k+1), Y₁ i) :
    ENNReal.ofReal a₁ * U ≤ 8*(fac (-s)*X₀ N) := by
  have h₁ : ENNReal.ofReal a₁ * ∑ i ∈ range k, Y₁ (n+1+i) ≤ 2*(fac (-s)*X₀ N) := by
    refine (mul_le_mul_right (sum_le_sum fun i hi' => hY (n+1+i)
      (by have := mem_range.mp hi';omega)) _).trans ?_
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_right (w.end_sum hi hs) _
  have h₂ : ENNReal.ofReal a₁ * ∑ i ∈ range (n+k+1), Y₁ i ≤ 2*(3*X₀ N) := by
    refine (mul_le_mul_right (sum_le_sum fun i hi' => hY i
      (Nat.le_of_lt_succ (mem_range.mp hi'))) _).trans ?_
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_right w.full _
  refine (mul_le_mul_right h _).trans ?_
  rw [mul_add,mul_left_comm _ (fac _)]
  exact (add_le_add h₁ (mul_le_mul_right h₂ _)).trans_eq (by ring)

lemma remove (ha : 0 < a₁) (hs : 8 ≤ a₁ * Real.exp (s/2))
    (h : ENNReal.ofReal a₁ * U ≤ 8*(fac (-s)*V)) :
    U ≤ fac (-(s/2))*V := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne'
    ENNReal.ofReal_ne_top).mp
  refine h.trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_ofNat (n:=8),fac,fac,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul ha.le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc,← Real.exp_add,show s/2 + -s = -(s/2) by ring]

lemma plain_eq (G : Model (Leg j)) (u : ℕ → ℝ) (n : ℕ) :
    part G n (plain u _) = fac (u n)*part G n (fun _ _ => 1) := by
  rw [part_mul G n _ (fac_fin _)]
  refine congrArg (part G n) (funext fun π => funext fun X => ?_)
  simp [Swale.plain]

lemma plain_fin (G : Model (Leg j)) (u : ℕ → ℝ) (h : ∀ i ≤ n, part G i (fun _ _ => 1) ≠ ∞) :
    total G n (plain u) ≠ ∞ := by
  unfold total
  refine ENNReal.sum_ne_top.mpr fun i hi => ?_
  rw [plain_eq]
  exact ENNReal.mul_ne_top (fac_fin _) (h _ (Nat.le_of_lt_succ (mem_range.mp hi)))

end Bulk.Cape
