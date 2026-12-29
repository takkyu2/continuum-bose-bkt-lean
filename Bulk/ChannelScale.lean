module

public import Bulk.MarinaBand
public import Bulk.MarinaIntegral
public import Bulk.JunctionSpace

/-! # Thermal scales bounded above and below by multiples of the density -/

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

structure Scale (M : ℝ) where
  d : ℝ
  T : ℝ
  pos : 0 < d
  hot : 0 < T
  lo : critical*(√T)^3 ≤ d
  hi : d ≤ M*(√T)^3

namespace Scale

variable (p : Scale M)

def time := 1/p.T
def ratio := p.d*p.time
def peak (I : ℝ) := 3*(p.d*I/p.T)

lemma time_pos : 0 < p.time := one_div_pos.mpr p.hot
lemma ratio_pos : 0 < p.ratio := mul_pos p.pos p.time_pos
lemma peak_pos (hi : 0 < I) : 0 < p.peak I := by
  have := p.pos
  have := p.hot
  unfold peak;positivity

lemma peak_eq (I : ℝ) : p.peak I = 3*I*p.ratio := by
  unfold peak ratio time;ring

lemma lower : critical ≤ p.d*(√p.time)^3 := by
  have := p.hot
  rw [time,Real.sqrt_div zero_le_one,Real.sqrt_one,div_pow,one_pow,← mul_div_assoc,
    mul_one,le_div_iff₀ (by positivity)]
  exact p.lo

lemma upper : p.d*(√p.time)^3 ≤ M := by
  have := p.hot
  rw [time,Real.sqrt_div zero_le_one,Real.sqrt_one,div_pow,one_pow,← mul_div_assoc,
    mul_one,div_le_iff₀ (by positivity)]
  exact p.hi

lemma ratio_le : p.ratio ≤ M*√p.T := by
  have := p.hot
  rw [ratio,time,← mul_div_assoc,mul_one,div_le_iff₀ this]
  exact p.hi.trans_eq (by rw [show (√p.T)^3 = √p.T*p.T by
    rw [pow_succ',Real.sq_sqrt this.le]];ring)

lemma ratio_lower : critical ≤ p.ratio*√p.time := by
  refine p.lower.trans_eq ?_
  rw [ratio,pow_succ,Real.sq_sqrt p.time_pos.le,mul_assoc]

end Scale

def dilute (M : ℝ) : Filter (Scale M) := Filter.comap Scale.d (𝓝 0)

lemma dilute_iff {P : Scale M → Prop} :
    (∀ᶠ p in dilute M, P p) ↔ ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ p : Scale M, p.d ≤ d₀ → P p := by
  rw [dilute,Filter.eventually_comap]
  constructor
  · intro hQ
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hQ
    refine ⟨r/2,by positivity,fun p hp => ?_⟩
    have h : ∀ q : Scale M, q.d = p.d → P q := hs (show p.d ∈ Metric.ball (0:ℝ) r by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos p.pos];linarith)
    exact h p rfl
  rintro ⟨r,hr,h⟩
  filter_upwards [eventually_le_nhds hr] with d hd p he
  exact h p (he.trans_le hd)

lemma small_d (M : ℝ) : Tendsto Scale.d (dilute M) (𝓝 0) :=
  tendsto_comap

lemma small_T (M : ℝ) : Tendsto Scale.T (dilute M) (𝓝 0) := by
  obtain ⟨d₀,h₀,h⟩ := Returns.small_ratio one_pos
  have hl : Tendsto (fun p : Scale M => √p.d) (dilute M) (𝓝 0) := by
    simpa using (small_d M).sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (.of_forall fun p => p.hot.le) ?_
  filter_upwards [(small_d M).eventually (ge_mem_nhds h₀)] with p hp
  simpa using h p.pos hp p.hot p.lo

lemma small_u (M : ℝ) : Tendsto Scale.ratio (dilute M) (𝓝 0) := by
  have hl : Tendsto (fun p : Scale M => M*√p.T) (dilute M) (𝓝 0) := by
    simpa using (small_T M).sqrt.const_mul M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (.of_forall fun p => p.ratio_pos.le) (.of_forall fun p => p.ratio_le)

lemma small_peak (M I : ℝ) : Tendsto (fun p => Scale.peak p I) (dilute M) (𝓝 0) := by
  simp_rw [Scale.peak_eq]
  simpa using (small_u M).const_mul (3*I)

lemma large_time (M : ℝ) : Tendsto Scale.time (dilute M) atTop := by
  have hl : Tendsto Scale.T (dilute M) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨small_T M,.of_forall fun p => p.hot⟩
  have he : (Scale.time (M:=M)) = Scale.T⁻¹ := by funext p;exact one_div _
  rw [he];exact hl.inv_tendsto_nhdsGT_zero

end Bulk.Channel
