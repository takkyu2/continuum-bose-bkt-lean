module

public import Bulk.SoundOpened
public import Bulk.GapTime

/-! # Summing over all pairs across a seam -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sound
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

open Cabin (index crest stamp total)
variable {b' : ℕ} {F' : Paths (k+1) j → Paths (k+1) j → ℝ≥0∞}

def term (i w : ℕ) := 1/(√(i+w+1:ℝ))^3

lemma one_row (n : ℕ) : ∑ i : Fin (n+1), term n i ≤ (√((n:ℝ)+1))⁻¹ := by
  have hm (i : Fin (n+1)) : term n i ≤ 1/(√(n+1:ℝ))^3 := by
    unfold term;gcongr;linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  refine (sum_le_sum fun i _ => hm i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one,
    pow_succ,Real.sq_sqrt (by positivity)]
  field_simp

lemma two_rows (n : ℕ) : (∑ i : Fin n, ∑ w : Fin n, term i w) ≤
    2 * ∑ i : Fin n, (√(i.val+1:ℝ))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (f:=fun i : Fin (n+1) => (√(i.val+1:ℝ))⁻¹)]
    simp only [Fin.val_castSucc,Fin.val_last]
    have he : ∑ i : Fin n, term i.val n ≤ (√(n+1:ℝ))⁻¹ := by
      have hr := one_row n
      rw [Fin.sum_univ_castSucc] at hr
      simp only [Fin.val_castSucc,Fin.val_last] at hr
      have hn : 0 ≤ term n n := by unfold term;positivity
      simp_rw [show ∀ i : Fin n, term i.val n = term n i.val by
        intro i;unfold term;rw [add_comm (i.val:ℝ)]]
      linarith
    have hf (i : Fin n) : ∑ w : Fin (n+1), term i.val w.val =
        ∑ w : Fin n, term i.val w.val + term i.val n := by
      rw [Fin.sum_univ_castSucc];rfl
    simp_rw [hf]
    rw [sum_add_distrib]
    linarith [one_row n]

def seamRate (C β : ℝ) (k : ℕ) := 4*C*Packing.K*√(k:ℝ)/√β

lemma seam_pos (hC : 0 < C) (ht : 0 < β) (hk : 0 < k) : 0 < seamRate C β k := by
  have := Packing.K_pos;unfold seamRate;positivity

lemma small_seam (hC : 0 < C) (ht : 0 < β) (k : ℕ) :
    cost C β k ≤ seamRate C β k := by
  have he (i w : Fin k) :
      β * (C * crest (delay β i w)) = C*Packing.K/√β * term i.rev.val w.val := by
    unfold delay crest term
    rw [Real.sqrt_mul (by positivity),mul_pow,pow_succ (√β) 2,Real.sq_sqrt ht.le]
    field_simp
  unfold cost
  simp_rw [he,← mul_sum]
  have hr := Equiv.sum_comp Fin.revPerm (fun i : Fin k => ∑ w : Fin k, term i.val w.val)
  simp only [Fin.revPerm_apply] at hr
  rw [hr]
  have hu := Gap.steps one_pos k
  simp only [one_mul,mul_one] at hu
  have hp := Packing.K_pos
  refine (mul_le_mul_of_nonneg_left ((two_rows k).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)))
    (by positivity : 0 ≤ C*Packing.K/√β)).trans_eq ?_
  unfold seamRate;ring

lemma adjacent (hv : IsRepulsive v) (hg : Guard v C H) (hL : 0 < L) (hh : 0 < h)
    (hR : 0 < R) (hl : 2*√(2*((k+1:ℕ):ℝ)*duration h j) < L) (hw : ∀ X y, W X y ≤ 1) :
    (localSource L h R s o W hm).charge
      (fun X Y => ENNReal.ofReal (cross (gas hv hL hh j) X Y)) ≤
    size R * ENNReal.ofReal (seamRate C (duration h j) (k+1)) :=
  (seam_cost hv hg hL hh hR hl hw).trans (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (small_seam hg.pos (duration_pos hh _) _)) _)

end Bulk.Sound
