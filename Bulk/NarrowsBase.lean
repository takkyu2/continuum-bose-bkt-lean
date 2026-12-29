module

public import Bulk.NarrowsGain
public import Bulk.NarrowsForward

/-! # A common scale for all terms across the particle window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Narrows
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
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Inward (duration phase duration_pos Guard)
open Inshore (mesh gas mesh_time)
open Breakers (Z)
open Lagoon (turns)
open Marina (Band)
open Classical
variable {γ ξ χ ζ ω₀ d₀ : ℝ}

open AddOne (step)
open Shore (den)
open Channel (Scale dilute twice fine)
open Strait (left right charge paid)
variable {P W γ₀ σ χ₀ ξ₀ y w₀ : ℝ} {G : Model (Leg j)} {S : ℝ≥0∞} {t₀ : Scale M}

def factor := 4+10*Real.exp 1
lemma factor_pos : 0 < factor := by unfold factor;positivity

def target (P x : ℝ) (k : ℕ) := ENNReal.ofReal (P*Real.exp (-(x*k)))

def base (P x : ℝ) (k N : ℕ) (V : ℝ≥0∞) := target P x k*N*V

def demand (P : ℝ) := 6*factor*Real.exp 4*P

lemma demand_pos (hP : 0 < P) : 0 < demand P := by have := factor_pos;unfold demand;positivity

lemma wide_lower (hP : 0 < P) (hn : N ≤ n)
    (h₁ : fac (-(x*k)-4)*V ≤ U)
    (h₂ : ENNReal.ofReal (1/2)*U ≤ Z G n) :
    3*ENNReal.ofReal factor*base P x k N V ≤ ENNReal.ofReal (demand P*n)*Z G n := by
  have hD := demand_pos hP
  have hf := factor_pos
  refine le_trans ?_ (mul_le_mul_right ((mul_le_mul_right h₁ _).trans h₂) _)
  unfold base target
  rw [← mul_assoc (ENNReal.ofReal (1/2)),← mul_assoc (ENNReal.ofReal (demand P*n)),
    ← mul_assoc (3*ENNReal.ofReal factor)]
  refine mul_le_mul_left ?_ _
  rw [fac,← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat (n:=3),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),← ENNReal.ofReal_mul (by positivity : 0 ≤ P*Real.exp (-(x*k))),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*factor),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold demand
  rw [Real.exp_sub,div_eq_mul_inv]
  have h := Real.exp_pos 4
  field_simp
  linarith [Nat.cast_le (α:=ℝ) |>.mpr hn]

lemma wide_error (hA : 0 < A) (hH : 0 < H) (hu : 0 < u) (hk : k*u ≤ K)
    (hn : n ≤ 2*N) (h₀ : H*K*A ≤ P*Real.exp (-(x*k)))
    (h₁ : Channel.Rare G A u q n) (h₂ : Z G n ≤ 2*V) :
    ENNReal.ofReal H*k*part G n (fun _ => Breakers.total G q) ≤ 4*base P x k N V := by
  refine (mul_le_mul_right (h₁.trans (mul_le_mul_right h₂ _)) _).trans ?_
  unfold base target
  rw [← mul_assoc (ENNReal.ofReal (A*u*n)),← mul_assoc (ENNReal.ofReal H*k),← mul_assoc 4]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat (n:=2),
    ← ENNReal.ofReal_ofNat (n:=4),← ENNReal.ofReal_mul hH.le,← ENNReal.ofReal_mul (by positivity : 0 ≤ A*u*n),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ H*k)]
  have hb : 0 ≤ P*Real.exp (-(x*k)) := le_trans (by have := le_trans (by positivity : 0 ≤ k*u) hk;positivity) h₀
  rw [← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ht : H*(k*u)*A ≤ P*Real.exp (-(x*k)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hH.le) hA.le).trans h₀
  have hn' : (n:ℝ) ≤ 2*N := by exact_mod_cast hn
  linarith only [mul_le_mul ht hn' (Nat.cast_nonneg _) hb]

end Bulk.Narrows
