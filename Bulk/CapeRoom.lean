module

public import Bulk.CapeFinite

/-! # Volume control and the number of reserved particles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cape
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

open Strait (Lawful Root view charge)
open Shore (dens_meas)
variable {f₀ g₀ : Leg j → ℝ} {F₀ U₀ : Obs (Leg j)} {τ σ₀ : ℝ}
    {π₀ : Perm ι} {W₀ : Finset ι}

variable {u₀ : ℕ → ℝ} {f₁ : Fin m → Leg j → ℝ} {a₁ b₁ : ℝ}

open Swale (tilt suffix plain tally)
open Narrows (Interior slope)
open Channel (Scale dilute twice)
variable {P : Scale ρ} {X₀ Y₁ : ℕ → ℝ≥0∞} {h₀ γ₀ : ℝ}

open Cane (Separated)
open Sound (indicator)
open Spread (vol)
variable {Q₀ : Fin m → Space}

lemma inside (ho : y ∈ ball o R) : Inside L R o y := by
  rw [Metric.mem_ball,dist_eq_norm] at ho
  have ht := Choice.torusNorm_le L (y-o) 0
  simp only [period_zero,add_zero] at ht
  exact ht.trans_lt ho

lemma volume_fit (hL : 0 < L) (hR : 0 < R) (h : Separated L R O)
    (ho : ∀ i, ball (O i) R ⊆ cell L) : m * (R^3*vol 1) ≤ L^3 := by
  have hh (i : Fin m) :
      ENNReal.ofReal (R^3*vol 1) ≤ ∫⁻ y in cell L, disk L (4*R) (O i) y := by
    rw [← Brook.ball_mass (O i) hR,← setLIntegral_one]
    refine le_trans ?_ (lintegral_mono_set (ho i))
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [disk,ite_eq_left (Cane.inside_mono (inside hy) (by linarith))]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ L^3)).mp
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ← nsmul_eq_mul,← Fintype.card_fin m,← card_univ,← sum_const]
  refine (sum_le_sum fun i _ => hh i).trans ?_
  rw [← lintegral_finsetSum _ (fun i _ => show Measurable (fun y => disk L (4*R) (O i) y)
    by fun_prop)]
  exact (lintegral_mono h).trans_eq (by rw [setLIntegral_one,volume_cell hL])

lemma centers (hL : 0 < L) (hd : 0 < d) (hA : 0 < A) (hB : 1 ≤ B) (he : 0 < ε)
    (ha : 1 ≤ A^3*vol 1*ε) (h : Separated L (A/√d) O)
    (ho : ∀ i, ball (O i) (A/√d) ⊆ cell L) :
    (m:ℝ)/(8*(B*√d)) ≤ ε*d*L^3 := by
  have hB' := one_pos.trans_le hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (volume_fit hL (by positivity) h ho)
    (mul_nonneg he.le hd.le))
  have he' : ε*d*(m*((A/√d)^3*vol 1)) = (m/√d)*(A^3*vol 1*ε) := by
    rw [div_pow,pow_succ (√d),Real.sq_sqrt hd.le]
    field_simp
  rw [he']
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ha)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg d),Real.sqrt_nonneg d])

def cap (N m : ℕ) (B : ℝ) := N+⌈(m:ℝ)/(8*B)⌉₊

def Band (d T ε L : ℝ) (N : ℕ) := Interior d T ε L N ∧ (N:ℝ) ≤ (1-4*ε)*d*L^3

lemma room (hL : 0 < L) (hd : 0 < d) (hA : 0 < A) (hB : 1 ≤ B) (he : 0 < ε)
    (ha : 1 ≤ A^3*vol 1*ε) (h : Separated L (A/√d) O)
    (ho : ∀ i, ball (O i) (A/√d) ⊆ cell L) (hn : Band d T ε L N)
    (hl : (l:ℝ)+2 ≤ ε*d*L^3) (hi : N ≤ i) (hi' : i ≤ cap N m (B*√d)+(l+1)) :
    Interior d T ε L i := by
  have hm := centers hL hd hA hB he ha h ho
  have hb := one_pos.trans_le hB
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/(8*(B*√d)))
  have ht : (N:ℝ) ≤ i := by exact_mod_cast hi
  have h₁ : (i:ℝ) ≤ ↑(cap N m (B*√d)+(l+1)) := Nat.cast_le.mpr hi'
  unfold cap at h₁;push_cast at h₁
  have h₂ : (i:ℝ) ≤ (1-ε)*d*L^3 := by linarith only [h₁,hu,hl,hm,hn.2]
  refine ⟨⟨hn.1.1.1.trans (mul_le_mul_of_nonneg_left ht (by norm_num)),?_,hn.1.1.2.2.trans ht⟩,h₂⟩
  linarith [show 0 < ε*d*L^3 by positivity]

end Bulk.Cape
