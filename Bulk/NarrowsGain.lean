module

public import Bulk.NarrowsBand

/-! # Net long-contact gain after truncation -/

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

lemma bare_upper (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hk : 1 ≤ k)
    (hn : k < n) (h : Fairway.Ratios v L T y n) :
    ∀ᶠ j in atTop, let G := mesh hv hL hT j
      part G n (Fairway.charge G (Strait.bare k j)) ≤
        ENNReal.ofReal (4*Real.exp (y*k)*n)*Z G n := by
  rcases k with _|k
  · omega
  filter_upwards [Fairway.sampled hv hL hT hn one_pos h] with j hj
  have hf : ∀ X y, Strait.bare (k+1) j X y ≤ 1 := fun _ _ => le_rfl
  simpa only [ENNReal.ofReal_one,one_mul] using
    hj (Strait.bare (k+1) j) measurable_const hf (by rw [ENNReal.ofReal_one];exact Fairway.basic hL hT hf)

lemma harvest (hB : 0 < B) (hH : 0 < H)
    (hk : q ≤ k) (h₁ : 2*B ≤ c*(k*u)) (h₂ : 16*Real.exp (y*k) ≤ H*B)
    (h : Channel.Yield G c u k n) (hz : Z G n ≠ ∞)
    (hb : part G n (Fairway.charge G (Strait.bare k j)) ≤
      ENNReal.ofReal (4*Real.exp (y*k)*n)*Z G n) :
    ENNReal.ofReal (B*n)*Z G n ≤ part G n (charge (left G q k H) _) := by
  let R := ENNReal.ofReal (B*n)*Z G n
  have hd : R + R ≤ k * part G n (Marina.contact G k) := by
    refine le_trans ?_ (mul_le_mul_right h _)
    unfold R
    rw [← add_mul,← mul_assoc,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
      linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg n (α:=ℝ))])) _
  have he : ENNReal.ofReal (4/H)*part G n (Fairway.charge G (Strait.bare k j)) ≤ R := by
    refine (mul_le_mul_right hb _).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [div_mul_eq_mul_div,div_le_iff₀ hH]
    linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n (α:=ℝ))]
  have hf : R ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz
  exact (ENNReal.add_le_add_iff_right hf).mp
    ((hd.trans (Strait.part_left G hk hH n)).trans (add_le_add le_rfl he))

end Bulk.Narrows
