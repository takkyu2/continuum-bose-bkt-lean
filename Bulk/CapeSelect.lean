module

public import Bulk.CapeAbsorb

/-! # Centering at the minimum forward slope -/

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

lemma select (hv : IsRepulsive v) (hL : 0 < L) (P : Scale ρ)
    (hα : 0 < α) (hi : α ≤ strength v) (hu : α*P.ratio ≤ 1)
    (hn : N < n) (hb : ∀ i, N ≤ i → i ≤ n → Interior P.d P.T ε L i)
    (hs : ∀ i : ℕ, ((i+1:ℕ):ℝ) ≤ P.d*L^3 → slope v L P.T i ≤ P.peak (strength v)) :
    ∃ i : ℕ, Interior P.d P.T ε L (i+1) ∧ slope v L P.T i ≤ P.peak (strength v) ∧
      slope v L P.T i - α*P.ratio ≤ 4*strength v*P.ratio ∧
      Peak (weighted (4*strength v*P.ratio) (slope v L P.T i - α*P.ratio) N v L P.T)
        (α*P.ratio) N n := by
  obtain ⟨i,hi₀,he⟩ := exists_min_image (Ico N n) (slope v L P.T) (nonempty_Ico.mpr hn)
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi₀
  have hh := hb (i+1) (by omega) hi₂
  have hx := hs i hh.1.2.1
  have hx' : P.peak (strength v) ≤ 4*strength v*P.ratio - α*P.ratio := by
    rw [P.peak_eq]
    linarith only [mul_le_mul_of_nonneg_right hi P.ratio_pos.le]
  have he' : 0 < α*P.ratio := mul_pos hα P.ratio_pos
  have hb₁ : slope v L P.T i - α*P.ratio ≤ 4*strength v*P.ratio := by linarith
  refine ⟨i,hh,hx,hb₁,slopes hv hL P.hot he' hu hb₁ hn.le ?_ ?_⟩
  · intro k hk
    exact (hs k ((Nat.cast_le.mpr (show k+1 ≤ N from hk)).trans (hb N le_rfl hn.le).1.2.1)).trans hx'
  intro k hk hk'
  rw [sub_add_cancel]
  exact he k (mem_Ico.mpr ⟨hk,hk'⟩)

lemma needed (hL : 0 < L) (hd : 0 < d) (hA : 0 < A) (hB : 1 ≤ B)
    (he : 0 < ε) (ha : 1 ≤ A^3*vol 1*ε) (h : Separated L (A/√d) O)
    (ho : ∀ i, ball (O i) (A/√d) ⊆ cell L) (hn : Band d T ε L N)
    (hl : (l:ℝ)+2 ≤ ε*d*L^3) :
    N < cap N m (B*√d)+(l+1) ∧ ∀ i, N ≤ i → i ≤ cap N m (B*√d)+(l+1) →
      Interior d T ε L i :=
  ⟨by unfold cap;omega,fun _ => room hL hd hA hB he ha h ho hn hl⟩

lemma charge (hv : IsRepulsive v) (hL : 0 < L) (P : Scale ρ)
    (hc : Lagoon.turns L (1/P.T) q 0 0 ≤ ENNReal.ofReal (2*P.d)) (Z : Paths (l+1) j) :
    let G := mesh hv hL P.hot j
    Littoral.price G q (field G Z) 0 ≤ ENNReal.ofReal (fee G q (field G Z)) := by
  unfold mesh
  exact (Gulf.price_real hv hL _ P.pos (by rw [Inshore.mesh_time P.hot];exact hc) Z).le

end Bulk.Cape
