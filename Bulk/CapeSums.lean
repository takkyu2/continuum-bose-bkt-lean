module

public import Bulk.SwaleWindow
public import Bulk.TernOffer

/-! # An exponential envelope on a finite interval around the prescribed coefficient -/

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

structure Peak (X : ℕ → ℝ≥0∞) (a : ℝ) (N n : ℕ) : Prop where
  pos : 0 < a
  small : a ≤ 1
  le : N ≤ n
  left : ∀ i < N, fac a * X i ≤ X (i+1)
  right : ∀ i, N ≤ i → i < n → fac a * X (i+1) ≤ X i

lemma tangent (ha : 0 < a₁) (h : fac a₁ * U ≤ V) :
    ENNReal.ofReal a₁ * U + U ≤ V := by
  rw [← one_mul U,← mul_assoc,mul_one,← add_mul,← ENNReal.ofReal_one,← ENNReal.ofReal_add ha.le
    zero_le_one]
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.add_one_le_exp _)) _).trans h

lemma Peak.before (w : Peak X₀ a₁ N n) (hi : i ≤ N) :
    ENNReal.ofReal a₁ * ∑ l ∈ range i, X₀ l ≤ X₀ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,mul_add,add_comm]
    exact (add_le_add le_rfl (ih (by omega))).trans (tangent w.pos (w.left i hi))

lemma Peak.after (w : Peak X₀ a₁ N n) (hi : N ≤ i) (hk : i+k ≤ n) :
    ENNReal.ofReal a₁ * ∑ l ∈ range k, X₀ (i+1+l) ≤ X₀ i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ',Nat.add_zero,add_comm,mul_add]
    have he := ih (i:=i+1) (by omega) (by omega)
    rw [show (∑ l ∈ range k, X₀ (i+1+(l+1))) = ∑ l ∈ range k, X₀ (i+1+1+l) from
      sum_congr rfl fun _ _ => congrArg X₀ (by omega)]
    exact (add_le_add le_rfl he).trans (tangent w.pos (w.right i hi (by omega)))

lemma Peak.full (w : Peak X₀ a₁ N n) :
    ENNReal.ofReal a₁ * ∑ l ∈ range (n+1), X₀ l ≤ 3*X₀ N := by
  have hn := w.le
  rw [show n+1 = N+1+(n-N) by omega,sum_range_add,sum_range_succ,mul_add,mul_add]
  have he : ENNReal.ofReal a₁ * X₀ N ≤ X₀ N :=
    mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr w.small)
  exact (add_le_add (add_le_add (w.before le_rfl) he)
    (w.after le_rfl (by omega))).trans_eq (by ring)

lemma Peak.decay (w : Peak X₀ a₁ N n) (hi : N ≤ i) (hk : i ≤ n) :
    fac (a₁*(i-(N:ℝ))) * X₀ i ≤ X₀ N := by
  induction i,hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    refine le_trans ?_ ((mul_le_mul_right (w.right i hi hk) _).trans (ih (by omega)))
    rw [← mul_assoc,fac_mul]
    push_cast
    exact le_of_eq (by ring_nf)

end Bulk.Cape
