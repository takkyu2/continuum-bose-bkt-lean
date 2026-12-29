module

public import Bulk.ChannelScale
public import Bulk.PorchTransfer

/-! # Simultaneous control of endpoint and interior configurations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Channel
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

open Porch (tick tick_pos tick_full)
open Surfside (Frame)
variable {p : Scale M}

def Prepared (hv : IsRepulsive v) (C R δ A ε : ℝ) (p : Scale M) (hL : 0 < L) (n j : ℕ) :=
  ∃ b : ℝ, Frame v C R L (tick p.T j) p.d b δ j ∧
    ∀ w, Marina.Clean (mesh hv hL p.hot j) L (2*b) (A*√p.time) ε w n

lemma many (p : Scale M) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, p.d*L^3 ≤ 2*n → k < n := by
  have hl := (tendsto_pow_atTop (α:=ℝ) (by decide : (3:ℕ) ≠ 0)).const_mul_atTop p.pos
  filter_upwards [hl.eventually (eventually_gt_atTop (2*(k:ℝ)))] with L h n hn
  exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith)

lemma ready (hv : IsRepulsive v) (hi : 0 < strength v) (g : Guard v C R) (he : 0 < ε)
    (M : ℝ) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 ≤ A ∧
    ∀ᶠ p : Scale M in dilute M, ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n : ℕ),
      p.d*L^3 ≤ 2*n → (n:ℝ) ≤ p.d*L^3 →
      ∀ᶠ j in atTop, Prepared hv C R δ A ε p hL n j := by
  obtain ⟨B,D,δ,hB,hD,hδ,h⟩ := Sandflat.global_bound hv hi he
  obtain ⟨A,hA,ha⟩ := Canal.small (show 0 < ε/(4*Real.exp 1) by positivity)
  let ζ := δ/8
  have hz : 0 < ζ := by unfold ζ;positivity
  refine ⟨ζ,A,hz,by linarith,?_⟩
  have h₁ := g.radius
  have h₂ := one_pos.trans_le hB
  filter_upwards [(small_d M).eventually (ge_mem_nhds hD),
    (small_d M).eventually (ge_mem_nhds (show 0 < 1/B by positivity)),
    (small_u M).eventually (ge_mem_nhds (show 0 < 1/B by positivity)),
    (small_d M).eventually (ge_mem_nhds (show 0 < (1/ζ)^2 by positivity)),
    (small_d M).eventually (ge_mem_nhds (show 0 < ζ/(2*R)^3 by positivity)),
    (small_peak M (strength v)).eventually (ge_mem_nhds zero_lt_one)]
    with p hd hd₁ hd₂ hd₃ hd₄ hpeak
  have h₃ := p.pos
  have h₄ := p.hot
  have hu : B*p.ratio ≤ 1 := (le_div_iff₀' h₂).mp hd₂
  have hU : p.ratio ≤ 1 := (le_mul_of_one_le_left p.ratio_pos.le hB).trans hu
  have hd' : B*p.d ≤ p.T := by
    rw [Scale.ratio,Scale.time,← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ h₄,one_mul] at hu
    exact hu
  obtain ⟨b,hb,_,hc⟩ := Junction.spacing hz p.pos hd₃
  have hb' : 2*R ≤ b := by
    have hf : p.d*(2*R)^3 ≤ p.d*b^3 := ((le_div_iff₀ (by positivity)).mp hd₄).trans_eq hc.symm
    exact le_of_not_gt fun hh => (not_lt_of_ge hf) (by gcongr)
  have hδ' : p.d*(2*b)^3 ≤ δ := by
    rw [mul_pow];unfold ζ at hc;linarith
  have ha' : 4*(Canal.rate A*Real.exp (p.peak (strength v))) ≤ ε := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hpeak) (by norm_num)) (Canal.rate_pos A).le).trans
        ((le_div_iff₀ (by positivity)).mp ha)
  filter_upwards [h p.d p.T (2*b) p.pos hd ((le_div_iff₀' h₂).mp hd₁) hd' p.lo
    (by positivity) hδ',Shore.activity hv hi p.pos p.hot,many p 1,
    eventually_gt_atTop (2*√p.time),eventually_ge_atTop b]
    with L hs hμ hm hl bl hL n hn hn'
  have hx : Fairway.Ratios v L p.T (p.peak (strength v)) n :=
    fun i hi => hμ i ((Nat.cast_le.mpr hi).trans hn')
  filter_upwards [Marina.clean hv hL p.hot (hm n hn) hx (by linarith : 0 ≤ A) ha'
    (hs hL p.hot n hn hn'),Porch.fine p.T] with j hj hfine
  refine ⟨b,⟨hv,g,hL,tick_pos p.hot j,hfine,?_,hb,bl,?_,hz,hc.ge,hb'⟩,hj⟩
  · rw [tick_full];exact hl
  rw [tick_full,mul_comm];exact hU

end Bulk.Channel
