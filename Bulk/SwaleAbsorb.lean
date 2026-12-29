module

public import Bulk.SwaleTilt

/-! # Absorbing the first moment by a single exponential tilt -/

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

variable {u₀ : ℕ → ℝ} {f₁ : Fin m → Leg j → ℝ} {a₁ b₁ : ℝ}

def cutoff (a B : ℝ) (m : ℕ) := a*(m/(8*B))

lemma exponential (hB : 0 < B) (ha : 0 < a₁) (hs : 8*B ≤ m*a₁) (ht : 0 ≤ t) (x : ℝ) :
    2*B * (Real.exp (x-a₁*t)*t) ≤
      ((m:ℝ)/2) * (Real.exp (x-a₁*t)+Real.exp (-cutoff a₁ B m)*Real.exp x) := by
  by_cases hx : 2*B*t ≤ (m:ℝ)/2
  · rw [mul_comm (Real.exp _),mul_left_comm]
    refine le_trans (le_of_eq (show t*(2*B*Real.exp (x-a₁*t)) = 2*B*t*Real.exp (x-a₁*t) by ring)) ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have h₁ : cutoff a₁ B m ≤ a₁*t/2 := by
    rw [cutoff,mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) ha.le]
  have h₂ : 2*B*t ≤ (m:ℝ)/2 * Real.exp (a₁*t/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a₁*t/2))
      (by positivity : 0 ≤ (m:ℝ)/2))
    linarith [mul_le_mul_of_nonneg_right hs ht,Nat.cast_nonneg (α:=ℝ) m]
  refine le_trans (le_of_eq (show 2*B * (Real.exp (x-a₁*t)*t) = 2*B*t*Real.exp (x-a₁*t) by ring))
    ((mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_)
  rw [mul_assoc,← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_add_of_nonneg_left
    (Real.exp_pos _).le)) (by positivity)
  rw [Real.exp_le_exp];linarith

def plain (u : ℕ → ℝ) : Obs (Leg j) := fun ι _ _ _ _ => fac (u (Fintype.card ι))

lemma absorb (hB : 0 < B) (ha : 0 < a₁) (hs : 8*B ≤ m*a₁)
    (hf : ∀ z, 0 ≤ f₀ z) (u : ℕ → ℝ) (q : ℕ) (π : Perm (Fin n)) (X : Paths n j) :
    let F := tilt u q a₁ f₀
    ENNReal.ofReal (2*B) * seated F q f₀ _ π X ≤
      ENNReal.ofReal ((m:ℝ)/2) * (F _ π X + fac (-cutoff a₁ B m)*plain u _ π X) := by
  intro F
  have ht := tally_nn hf q π X
  simp only [seated,F,tilt,plain,fac]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (exponential hB ha hs ht _)

lemma half (G : Model (Leg j)) (u : ℕ → ℝ) (q N : ℕ)
    (hB : 0 < B) (ha : 0 < a₁) (hs : 8*B ≤ m*a₁) (hf : Measurable f₀) (hf' : ∀ z, 0 ≤ f₀ z) :
    let F := tilt u q a₁ f₀
    ENNReal.ofReal (2*B) * total G N (seated F q f₀) ≤ ENNReal.ofReal ((m:ℝ)/2) *
      (total G N F + fac (-cutoff a₁ B m)*total G N (plain u)) := by
  intro F
  rw [total_mul _ _ _ ENNReal.ofReal_ne_top,total_mul _ _ _ (fac_fin _),
    ← total_add _ _ _ _ (fun n π => (tilt_legal u q a₁ hf).meas π),
    total_mul _ _ _ ENNReal.ofReal_ne_top]
  exact total_mono fun _ _ π X => absorb hB ha hs hf' u q π X

end Bulk.Swale
