module

public import Bulk.FairwayFar
public import Bulk.ShorePhysical

/-! # Transferring a bound to the original mesh normalization -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fairway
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


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

variable {W : Paths (k+1) j → Space → ℝ≥0∞} {D : Paths (1+p) j}
open Anchor (apply₂)

open Inward (duration)
open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open Inlet Cut Unfold

def Ratios (v : Space → ℝ≥0∞) (L T x : ℝ) (n : ℕ) :=
  ∀ i, i+1 ≤ n → Shore.den v L T i / Shore.den v L T (i+1) ≤ Real.exp x

lemma strict (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ)
    (hab : A < b) (hb : 0 < b) :
    ∀ᶠ j in atTop, ENNReal.ofReal A * Surf.Z v L T n ≤
      ENNReal.ofReal b * Z (Inshore.mesh hv hL hT j) n := by
  have hz : 0 < Surf.Z v L T n := ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT n)
  have hZ : Surf.Z v L T n ≠ ∞ := ENNReal.ofReal_ne_top
  have hh : ENNReal.ofReal A * Surf.Z v L T n < ENNReal.ofReal b * Surf.Z v L T n :=
    (ENNReal.mul_lt_mul_iff_left hz.ne' hZ).mpr ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hab)
  have h₁ := ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal b) (Inshore.unit hv hL hT n)
    (Or.inr ENNReal.ofReal_ne_top)
  exact (h₁.eventually (lt_mem_nhds hh)).mono fun _ h => (le_of_lt h)

lemma sampled (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hn : k+1 < n)
    (hs : 0 < s) (hz : Ratios v L T x n) :
    ∀ᶠ j in atTop, ∀ W : Paths (k+1) j → Space → ℝ≥0∞,
      Measurable (Function.uncurry W) → (∀ X y, W X y ≤ 1) →
      budget L T W (ENNReal.ofReal s) →
      let G := Inshore.mesh hv hL hT j
      part G n (charge G W) ≤
        ENNReal.ofReal (4*(s*Real.exp (x*((k+1:ℕ):ℝ)))*n) * Z G n := by
  let r := s*Real.exp (x*((k+1:ℕ):ℝ))
  have hn' : 0 < n := by omega
  have hr : 0 < r := by unfold r;positivity
  have hp : 0 < Surf.Z v L T n := ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT n)
  let U := ENNReal.ofReal (r*n) * Surf.Z v L T n
  have hu : 0 < U := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hp.ne'
  have hd := Shore.den_cap hv hL hT hz n le_rfl (k+1) hn.le
  have hh : 2 * ENNReal.ofReal s * ((n-(k+1):ℕ):ℝ≥0∞) * Surf.Z v L T (n-(k+1)) ≤ 2 * U := by
    refine (mul_le_mul' (mul_le_mul_right (Nat.cast_le.mpr (Nat.sub_le _ _)) _) hd).trans_eq ?_
    unfold U r
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_mul hs.le]
    unfold Surf.Z Shore.den
    ring
  filter_upwards [bound hv hL hT hn hu,strict hv hL hT n
    (show 2*(r*n)+r*n < 4*r*n by nlinarith [mul_pos hr (Nat.cast_pos (α:=ℝ) |>.mpr hn')])
    (by positivity)] with j h₀ h₁
  intro W hW hw hb G
  refine (h₀ W _ hW hw hb).trans ((add_le_add hh le_rfl).trans ?_)
  refine le_trans ?_ h₁
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat,add_mul,mul_assoc]
end Bulk.Fairway
