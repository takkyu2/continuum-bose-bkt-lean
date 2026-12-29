module

public import Bulk.TernPolicy

/-! # A choice of lengths uniform in the slope, volume and mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tern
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

open Brook (zed)
open Sound (seamRate)
variable {c₀ z₀ w₀ τ η₀ : ℝ}

open Channel (Scale dilute)
open Gulf (Ready Small premium amount)
open Sound (seamRate)
variable {P : Scale ρ} {J w₁ w₂ Z₀ : ℝ}

lemma Policy.fits (p : Policy I H K A B D M δ α) (hd : P.d ≤ 1) (hk : k*P.ratio ≤ 2*K) :
    H ≤ (A/√P.d)/4 ∧ D*√(k*P.time) ≤ (A/√P.d)/4 := by
  have hD := one_pos.trans_le p.cutoff
  have hp := P.pos
  have ht := P.time_pos
  constructor
  · have hle : √P.d ≤ 1 := by simpa using Real.sqrt_le_sqrt hd
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    have := p.range
    exact (mul_le_of_le_one_right (by positivity) hle).trans (by linarith [p.big])
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity),mul_right_comm,mul_assoc D,
    ← Real.sqrt_mul (by positivity),mul_comm _ (4:ℝ)]
  rw [Channel.Scale.ratio,mul_comm P.d,← mul_assoc] at hk
  exact le_trans (by gcongr) p.excursion

lemma Policy.near (p : Policy I H K A B D M δ α) (hC : 0 < C)
    (hw : 1 ≤ root P) (hk : k*P.ratio ≤ 2*K)
    (hm : 2*((4*C*Packing.K*√(2*K/critical))*(heightVolume A*M^11)) ≤ root P) :
    64*(A/√P.d)^3*seamRate C P.time k*(Cabin.crest (1/P.d)*M^11) ≤ 1/2 := by
  have hK := one_pos.trans_le p.length
  have hA := one_pos.trans_le p.radius
  have hM := one_pos.trans_le p.regular
  have he := hv_pos hA
  have hx := root_pos P
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right (Tern.near hw hC hK hk)
    (by positivity : 0 ≤ heightVolume A*M^11)) ?_)
  · rw [← size P.pos];exact le_of_eq (by ring)
  rw [div_mul_eq_mul_div,div_le_iff₀ hx]
  linarith

def Chosen (P : Scale ρ) (C H I K A B D M δ α : ℝ) :=
  ∃ i : ℕ, 6 ≤ 2^i ∧ ∀ k q : ℕ, K ≤ k*P.ratio → k*P.ratio ≤ 2*K →
    q*P.ratio ≤ δ → ∀ a₀ ≤ P.peak I,
      Ready C H P.d P.time (A/√P.d) D M (B*√P.d) I (4*I*P.ratio*q)
        (a₀-2*(α*P.ratio)) a₀ k (2*2^i)

lemma Policy.choose (p : Policy I H K A B D M δ α) (hC : 0 < C) (ρ : ℝ) :
    ∀ᶠ P : Scale ρ in dilute ρ, Chosen P C H I K A B D M δ α := by
  have ht := large_root ρ
  have hI := p.strength
  have hK := one_pos.trans_le p.length
  have hA := one_pos.trans_le p.radius
  have hM := one_pos.trans_le p.regular
  have hc := critical_pos
  filter_upwards [(Channel.small_d ρ).eventually (ge_mem_nhds zero_lt_one),
    ht.eventually (eventually_ge_atTop 12),
    ht.eventually (eventually_ge_atTop (((7:ℕ)!:ℝ)/√critical)),
    ht.eventually (eventually_ge_atTop
      (2*((4*C*Packing.K*√(2*K/critical))*(heightVolume A*M^11)))),
    ht.eventually (eventually_ge_atTop
      ((2*(2*K/critical)*√ρ)*(heightVolume A*exterior K M I)))]
    with P hd hw hh hnear hfar
  obtain ⟨i,hi,hl,hu⟩ := dyadic hw
  refine ⟨i,hi,fun k q hk hk' hq a₀ ha => ?_⟩
  have hx := root_pos P
  have hu' := P.ratio_pos
  have hd' := P.pos
  have hpay := p.pay hk' ha
  have hm := minimum_pos I K
  have hs := Fjord.share_pos
  have hdec : Real.exp (-((2*2^i:ℕ):ℝ)) ≤ √P.d := enough hl (by
    rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp hh)
  refine ⟨P.pos,?_,zero_le_one.trans p.cutoff,?_,(size P.pos A).le.trans p.height,
    p.mass.trans (by gcongr),p.tail.trans (by gcongr),p.slack hk' a₀,
    hdec.trans (le_mul_of_one_le_left (by positivity) p.coefficient),by positivity,p.reserved hk' hq⟩
  · rw [div_le_iff₀ P.pos]
    rw [Channel.Scale.ratio] at hk
    exact p.length.trans (hk.trans_eq (by ring))
  have hf := p.fits hd hk'
  refine ⟨by positivity,hf.1,hf.2,Cabin.crest_pos (by positivity),p.regular,
    p.near hC (by linarith) hk' hnear,(far hA hI hM hK hk' hu).trans ?_,
    (external hI hM hk').trans (mul_le_mul_of_nonneg_right p.outer (Real.sqrt_nonneg _))⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hx,one_mul]
  exact hfar

end Bulk.Tern
