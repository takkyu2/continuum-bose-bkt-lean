module

public import Bulk.ChannelGain
public import Bulk.ChannelLoss

/-! # A gain independent of the chosen upper bound on the segment length -/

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

def twice (j : ℕ) := j+j+1

lemma even (j : ℕ) : twice j+1 = 2*(j+1) := by unfold twice;omega

lemma fine : Tendsto twice atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun j => by unfold twice;dsimp;omega) tendsto_id

lemma radius (he : 0 < ε) (hi : 0 < I) (M : ℝ) :
    ∃ H : ℝ, 0 < H ∧ 1 ≤ Marina.size ε * H^3 ∧
      ∀ K : ℝ, 0 < K → ∀ᶠ p : Scale M in dilute M, ∀ k : ℕ, k*p.ratio ≤ K →
      ∑ i ∈ range k, Fairway.profile H i * Real.exp (p.peak I*((i+1:ℕ):ℝ)) ≤
        ε*Marina.size ε*H^3 := by
  have hc := Marina.size_pos he
  obtain ⟨H,hH,h⟩ := Fairway.radius (mul_pos he hc) (1/Marina.size ε)
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hH
  refine ⟨H,one_pos.trans_le h₀,?_,fun K hK => ?_⟩
  · refine ((div_le_iff₀' hc).mp h₁).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    exact le_self_pow₀ h₀ (by decide)
  obtain ⟨δ,hδ,hs⟩ := h (3*I*K) (by positivity)
  filter_upwards [(small_peak M I).eventually (ge_mem_nhds hδ)] with p hp k hk
  refine hs (p.peak_pos hi).le hp ?_
  rw [Scale.peak_eq,mul_assoc,mul_comm p.ratio]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

theorem positive (hv : IsRepulsive v) (hi : 0 < strength v) (he : 0 < ε) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 0 < K → ∀ᶠ p : Scale M in dilute M,
      ∀ k : ℕ, 1 ≤ k → k*p.ratio ≤ K →
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n : ℕ), Band p.d p.T ε L n →
      ∀ᶠ j in atTop, Yield (mesh hv hL p.hot (twice j)) c p.ratio k n := by
  obtain ⟨C,R,g⟩ := Inward.guard hv
  obtain ⟨δ,A,hδ,hA,hr⟩ := ready hv hi g he M
  obtain ⟨H,hH,h₁,h₂⟩ := radius he hi M
  refine ⟨floor v C δ A H ε M,floor_pos hi g.pos hδ A H he hM,fun K hK => ?_⟩
  obtain ⟨D,hD,hs⟩ := Marina.surplus hv hi he hK
  filter_upwards [hr,h₂ K hK,(small_d M).eventually
    (ge_mem_nhds (show 0 < D/strength v^3 by positivity)),
    (large_time M).eventually (eventually_ge_atTop (R^2))]
    with p hp hu hd ht k hk hk'
  have hs' := hs p.pos p.hot p.lo ((le_div_iff₀ (by positivity)).mp hd) hk hk'
  have hR : R ≤ √p.time := (Real.sqrt_sq g.radius.le).symm.le.trans (Real.sqrt_le_sqrt ht)
  filter_upwards [hp,hs',Shore.activity hv hi p.pos p.hot,many p k,
    eventually_ge_atTop (H*√p.time),eventually_gt_atTop (2*√(k*p.time))]
    with L h₀ h₃ h₄ h₅ hl hl' hL n hn
  have hx : Fairway.Ratios v L p.T (p.peak (strength v)) n :=
    fun i hi => h₄ i ((Nat.cast_le.mpr hi).trans hn.2.1)
  have h₆ := Fairway.returns_mean hv hL p.hot hH (h₅ n hn.1) hx hl' (hu k hk')
  filter_upwards [fine.eventually (h₀ hL n hn.1 hn.2.1),
    fine.eventually (h₃ hL p.hot n hn),fine.eventually (Marina.finite hv hL p.hot n),
    fine.eventually h₆] with j hj hj' hf ht'
  exact yield_one he hH hA hM hi hk (even j) hR hn.1 hl h₁ hj hf hj' ht'

end Bulk.Channel
