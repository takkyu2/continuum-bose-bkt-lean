module

public import Bulk.MarinaUnmatched

/-! # A matching with an explicit charge for each leftover source -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Marina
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


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

open Sail (path trail)
open Deck (flag)
open Fairway (returns escapes)
open Surfside (Spaced Frame)
open Breakers (Z)
open Cove (Vec)
open Classical
variable {σ : Perm ι} {w₀ i₀ : ι} {f : ι → κ} {J J' I₀ : Finset (Fin n)}
    {G : Model (Leg j)} {γ ξ χ ζ : ℝ}

open Wire (mark mark_and mark_imp mark_nn mark_union mark_or mark_true mark_false)
variable {J₀ U₀ : Finset ι} {τ : ι → ι}

def size (ε : ℝ) := ε*critical/1024

lemma size_pos (he : 0 < ε) : 0 < size ε := by have := critical_pos;unfold size;positivity

lemma occupancy (he : 0 < ε) (hd : 0 < d) (hH : 0 < H) (_ht : 0 < t)
    (hc : critical ≤ d*(√t)^3) (hn : d*L^3 ≤ 2*n)
    (hm : (m:ℝ)^3*(H*√t)^3 ≤ 512*L^3) :
    (m:ℝ)^3 * (size ε * H^3)^2 ≤ (size ε * H^3) * (ε*n) := by
  have hg := size_pos he
  have hh : (m:ℝ)^3 * (H^3 * critical) ≤ 1024*n := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ H^3)) (by positivity : 0 ≤ (m:ℝ)^3)).trans ?_
    rw [mul_pow] at hm
    linarith only [mul_le_mul_of_nonneg_left hm hd.le,hn]
  rw [sq,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold size
  linarith only [mul_le_mul_of_nonneg_left hh he.le]

lemma spatial (G : Model (Leg j)) (he : 0 < ε) (hd : 0 < d) (hH : 0 < H) (ht : 0 < t)
    (hc : critical ≤ d*(√t)^3) (hn : d*L^3 ≤ 2*n) (hl : H*√t ≤ L)
    (ha : 1 ≤ size ε * H^3)
    (hj : ∀ i ∈ J, k < (orbit π i).card) (Y : Paths n j) :
    let A := ENNReal.ofReal (size ε*H^3)
    ∃ S ⊆ J, ∃ τ : Fin n → Fin n, (∀ i ∈ S, τ i ∈ J) ∧ Set.InjOn τ ↑S ∧
      (∀ i ∈ S, Apart π k i (τ i) ∧ torusNorm L (Y (τ i) 0-Y i 0) < H*√t) ∧
      A * J.card ≤ 2*A*S.card + A*ENNReal.ofReal (ε*n) + 2 * returns G L (H*√t) k π Y := by
  intro A
  have hh : 0 < H*√t := by positivity
  obtain ⟨m,hm,hu,hc'⟩ := Sandflat.boxes hh hl
  have : NeZero m := ⟨hm.ne'⟩
  let f (i : Fin n) := boxOf L m (Y i 0)
  have hf (i w) (h : f i = f w) : torusNorm L (Y w 0-Y i 0) < H*√t :=
    (Sandflat.near hm (hh.trans_le hl) h.symm).trans_lt (by linarith)
  have hcc : (Fintype.card (Fin 3 → ZMod m):ℝ) * (size ε * H^3)^2 ≤ (size ε * H^3) * (ε*n) := by
    simpa [ZMod.card] using occupancy he hd hH ht hc hn hc'
  obtain ⟨S,hs,τ,h₁,h₂,h₃,h₄⟩ := choose G ha hj hf hcc
  refine ⟨S,hs,τ,h₁,h₂,fun i hi => ⟨(h₃ i hi).1,hf _ _ (h₃ i hi).2⟩,?_⟩
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (one_pos.trans_le ha).le] at h₄
  exact h₄

end Bulk.Marina
