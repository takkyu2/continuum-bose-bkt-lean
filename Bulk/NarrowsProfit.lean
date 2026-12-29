module

public import Bulk.NarrowsSlope

/-! # Choosing the gain before the short-loop cutoff -/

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

lemma choose (hc : 0 < c) (hP : 0 < P) (hi : 0 < I) :
    ∃ K H A : ℝ, 1 ≤ K ∧ Costs c (2*K) P H A ∧
    ∀ (u x : ℝ) (k : ℕ), K ≤ k*u → k*u ≤ 2*K → x ≤ 3*I*u →
      Valid c (2*K) P H A u (3*I*u) x k := by
  let K := max 1 (2*demand P/c)
  have hk : 1 ≤ K := le_max_left ..
  have hk' := one_pos.trans_le hk
  have hd := demand_pos hP
  let X := 3*I*(2*K)
  let H := 16*Real.exp X/demand P
  have hH : 0 < H := by unfold H;positivity
  let A := P*Real.exp (-X)/(H*(2*K))
  have hA : 0 < A := by unfold A;positivity
  refine ⟨K,H,A,hk,⟨hc,by positivity,hP,hH,hA⟩,fun u x k h₁ h₂ hx => ?_⟩
  have h₃ : 3*I*u*k ≤ X := by
    rw [mul_assoc,mul_comm u]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  refine ⟨h₂,?_,?_,?_⟩
  · rw [mul_comm c]
    exact (div_le_iff₀ hc).mp ((le_max_right ..).trans h₁)
  · unfold H;rw [div_mul_cancel₀ _ hd.ne']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₃) (by norm_num)
  unfold A;rw [mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_right hx
      (Nat.cast_nonneg _)).trans h₃))) hP.le

theorem profit (hv : IsRepulsive v) (hi : 0 < strength v)
    (he : 0 < ε) (he' : ε < 1) (hM : 0 < M) (hP : 0 < P) :
    ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ ∀ᶠ t : Scale M in dilute M,
      ∀ k q : ℕ, K ≤ k*t.ratio → k*t.ratio ≤ 2*K →
      1 ≤ q → q ≤ k → q*t.ratio ≤ δ → High v t hv ε P k q := by
  obtain ⟨c,hc,hg⟩ := Channel.positive hv hi he hM
  obtain ⟨K,H,A,hK,hc',hf⟩ := choose hc hP hi
  obtain ⟨p,hp,hR⟩ := Littoral.reverse_bound (2*strength v*(2*K))
  obtain ⟨γ,hγ,hl⟩ := Channel.errors hv hi hc'.rare M
  have hd : 0 < (p:ℝ)*(2*strength v) := by positivity
  refine ⟨K,min γ (1/(p*(2*strength v))),hK,lt_min hγ (one_div_pos.mpr hd),?_⟩
  filter_upwards [hg _ hc'.width,hl,chemical hv hi he he' M] with t hg' hl' hs k q hk hu hq hq' hd'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hd'
  refine high hv hi he hc' (p:=p) hR hq hq' ((le_div_iff₀' hd).mp h₂)
    ?_ (hg' k (hq.trans hq') hu) (hl' q h₁) hs
  rw [Scale.peak_eq]
  exact fun x hx => hf _ _ k hk hu hx

end Bulk.Narrows
