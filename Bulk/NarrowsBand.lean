module

public import Bulk.StraitPaid
public import Bulk.ReefPhysical
public import Bulk.CoveNear

/-! # Chemical potential in the interior of a density band -/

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

def Interior (d T ε L : ℝ) (n : ℕ) :=
  Band d T ε L n ∧ (n:ℝ) ≤ (1-ε)*d*L^3

def slope (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) := Real.log (step (den v L T) n)

lemma log_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : step (den v L T) n ≤ Real.exp x) : slope v L T n ≤ x :=
  (Real.log_le_iff_le_exp (div_pos (Tag.partition_pos hv hL hT _) (Tag.partition_pos hv hL hT _))).mpr h

lemma chemical (hv : IsRepulsive v) (hi : 0 < strength v) (he : 0 < ε) (he' : ε < 1) (M : ℝ) :
    ∀ᶠ p : Scale M in dilute M, ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, Band p.d p.T ε L (n+1) →
      1 ≤ step (den v L p.T) n := by
  obtain ⟨d₀,a,h₀,ha,h⟩ := Reef.uniform_chemical hv hi he he'
  filter_upwards [(Channel.small_d M).eventually (ge_mem_nhds h₀)] with p hp
  let b := critical*(√p.T)^3
  let d := b+35*ε*p.d
  have hd := p.pos
  have ht := p.hot
  have h₁ := critical_pos
  have hd' : 0 < d := by unfold d b;positivity
  by_cases h₂ : d ≤ p.d
  · have hc : b ≤ (1-ε)*d := by
      have := mul_le_mul_of_nonneg_left h₂ he.le
      unfold d at *;linarith [mul_pos he hd]
    obtain ⟨L₀,hL₀,hh⟩ := h d p.d p.T 1 hd' h₂ hp ht one_pos hc
    filter_upwards [eventually_ge_atTop L₀] with L hl n hn
    have hl' := one_pos.trans_le (hL₀.trans hl)
    obtain ⟨hz,hz',h₃,_⟩ := hh L n hl hn.2.2 hn.2.1
    have h₄ : 0 < slope v L p.T n :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h₃) ht.le
    exact (Real.log_pos_iff (div_pos hz hz').le).mp h₄ |>.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl n hn
  exact False.elim (h₂ ((mul_le_mul_iff_left₀ (show 0 < L^3 by positivity)).mp
    (hn.2.2.trans hn.2.1)))

lemma interior (hd : 0 < d) (he : 0 < ε) (T : ℝ) (r : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ N, Interior d T ε L N →
      r ≤ N ∧ ∀ n, N ≤ n → n ≤ N+r → Band d T ε L n ∧ n ≤ 2*N := by
  obtain ⟨L₀,_,h⟩ := AddOne.room hd (lt_min he (by norm_num : (0:ℝ)<1/2)) one_pos one_pos r
  filter_upwards [eventually_ge_atTop L₀,eventually_gt_atTop (0:ℝ)] with L hl hL N hn
  have hh := (h L hl).1
  have h₁ := hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (min_le_left ..) hd.le) (show 0 ≤ L^3 by positivity))
  have h₂ := hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (min_le_right ..) hd.le) (show 0 ≤ L^3 by positivity))
  have hr : r ≤ N := Nat.cast_le (α:=ℝ) |>.mp (by linarith [hn.1.1])
  refine ⟨hr,fun n hi hu => ⟨⟨hn.1.1.trans (by gcongr),?_,hn.1.2.2.trans (by gcongr)⟩,by omega⟩⟩
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_add];linarith [hn.2]

end Bulk.Narrows
