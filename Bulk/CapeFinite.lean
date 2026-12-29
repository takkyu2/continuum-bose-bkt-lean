module

public import Bulk.CapePrice

/-! # The fixed-particle Laplace bound when the price slopes bracket all ratios -/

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

def tiltAt (q : ℕ) (a : ℝ) (f : Leg j → ℝ) (π : Perm (Fin N)) (X : Paths N j) :=
  fac (-(a*tally q f π X))

lemma tiltAt_meas (hf : Measurable f₀) (q : ℕ) (a : ℝ) (π : Perm (Fin N)) :
    Measurable (tiltAt q a f₀ π) :=
  fac_meas.comp (measurable_const.mul (Swale.tally_meas hf _ _)).neg

lemma finite (h : ∀ i, Gulf.Credit G q l (x*q) (b₁-a₁) B (f₁ i))
    (hB : 0 < B) (ha : 0 < a₁) (hm : 0 < m) (hs : 8*B ≤ m*a₁)
    (hl : q < l+1) (hf : ∀ i, Measurable (f₁ i)) (h₀ : ∀ i z, 0 ≤ f₁ i z)
    (h₁ : ∀ z, ∑ i, f₁ i z ≤ 1) (hn : N ≤ n)
    (hp : ∀ Z : Paths (l+1) j, Littoral.price G q (field G Z) 0 ≤ ENNReal.ofReal (fee G q (field G Z)))
    (hx : 0 ≤ x) (hy : b₁ ≤ x)
    (ht : Swale.cutoff a₁ B m ≤ a₁*(n-(N:ℝ)))
    (hw : 8 ≤ a₁*Real.exp (Swale.cutoff a₁ B m/2))
    (hpk : Peak (weighted x b₁ N v L T) a₁ N (n+(l+1)))
    (hu : ∀ i ≤ n+(l+1), part G i (fun _ _ => 1) ≤ 2*Surf.Z v L T i) :
    part G N (tiltAt q a₁ (fun P => ∑ i, f₁ i P)) ≤
      fac (-(Swale.cutoff a₁ B m/2))*Surf.Z v L T N := by
  let u := price x b₁ N
  have hs₁ (n i : ℕ) (hi : i < q) : u (i+1+n) ≤ u n + x*q :=
    (gains hy i n N).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hi) hx))
  have hs₂ (n : ℕ) : (b₁-a₁+a₁)*(l+1:ℕ) + u n ≤ u (l+1+n) := by
    rw [sub_add_cancel];exact (gains hy l n N).1
  have hfin (i : ℕ) (hi : i ≤ n+(l+1)) : part G i (fun _ _ => 1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) (hu i hi)
  have hc := Swale.window h hB ha hm hs hl hf h₀ h₁ hn hp hs₁ hs₂ (plain_fin G u hfin)
  have he : tilt u q a₁ (fun P => ∑ i, f₁ i P) (Fin N) =
      tiltAt q a₁ (fun P => ∑ i, f₁ i P) (N:=N) := by
    funext π X
    simp only [tilt,tiltAt,Fintype.card_fin,u,price,Basin.price,sub_self,mul_zero,min_self,zero_sub]
  rw [he] at hc
  have hy' (i : ℕ) (hi : i ≤ n+(l+1)) :
      part G i (plain u _) ≤ 2*weighted x b₁ N v L T i := by
    rw [plain_eq,weighted,mul_left_comm 2]
    exact mul_le_mul_right (hu i hi) _
  have h' := hpk.errors hn ht hy' hc
  rw [center] at h'
  exact remove ha hw h'

end Bulk.Cape
