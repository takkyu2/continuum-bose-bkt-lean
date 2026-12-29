module

public import Bulk.TernRoot

/-! # Uniform comparison of the strip costs with the contact scale -/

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

lemma height (hd : 0 < d) : Cabin.crest (1/d) = Packing.K * (√d)^3 := by
  rw [Cabin.crest,Real.sqrt_div zero_le_one,Real.sqrt_one]
  field_simp

def heightVolume (A : ℝ) := 64*A^3*Packing.K

lemma hv_pos (hA : 0 < A) : 0 < heightVolume A := by
  have := Packing.K_pos;unfold heightVolume;positivity

lemma size (hd : 0 < d) (A : ℝ) :
    64*(A/√d)^3*Cabin.crest (1/d) = heightVolume A := by
  rw [height hd,heightVolume]
  field_simp

def exterior (K M I : ℝ) := 2*K*I*Packing.K*M^11

lemma external (hI : 0 < I) (hM : 0 < M) (hk : k*P.ratio ≤ 2*K) :
    k*(P.time*I)*(Cabin.crest (1/P.d)*M^11) ≤ exterior K M I * √P.d := by
  have hd := P.pos
  have hp := Packing.K_pos
  rw [height hd,pow_succ,Real.sq_sqrt hd.le,exterior]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ I*Packing.K*M^11*√P.d) |>.trans_eq (by ring))
  rw [Channel.Scale.ratio];ring

lemma far (hA : 0 < A) (hI : 0 < I) (hM : 0 < M) (hK : 0 < K)
    (hk : k*P.ratio ≤ 2*K) (hm : (m:ℝ) ≤ 2*root P) :
    m * Gulf.distant (A/√P.d) P.time I (Cabin.crest (1/P.d)) M k ≤
    (2*(2*K/critical)*√ρ)/root P * (heightVolume A * exterior K M I) := by
  have ha := hv_pos hA
  have hp := Packing.K_pos
  have hb : 0 < exterior K M I := by unfold exterior;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (many hK hm hk) (mul_pos ha hb).le)
  refine le_trans ?_ (le_of_eq (show m*(heightVolume A*k*(exterior K M I*√P.d)) =
    m*(k*√P.d)*(heightVolume A*exterior K M I) by ring))
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left
    (external hI hM hk) (by positivity : 0 ≤ heightVolume A*k))) (by positivity)
  rw [← size P.pos,Gulf.distant]
  exact le_of_eq (by ring)

lemma near (hw : 1 ≤ root P) (hC : 0 < C) (hK : 0 < K) (hk : k*P.ratio ≤ 2*K) :
    seamRate C P.time k ≤ (4*C*Packing.K*√(2*K/critical))/root P := by
  have h := root_pos P
  have hp := Packing.K_pos
  have hc := critical_pos
  have he : √(k:ℝ) ≤ √(2*K/critical)*root P^2 := by
    refine (Real.sqrt_le_sqrt (length_bound hk)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity),show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sqrt_sq (by positivity)]
  rw [seamRate,← fourth,div_le_div_iff₀ (by positivity) h]
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ 4*C*Packing.K)) h.le).trans ?_
    rw [← mul_assoc, mul_assoc (4*C*Packing.K*_),← pow_succ]
    gcongr;norm_num

end Bulk.Tern
