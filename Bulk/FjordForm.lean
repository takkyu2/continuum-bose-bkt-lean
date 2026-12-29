module

public import Bulk.FjordMass
public import Bulk.MooringArc

/-! # From the open-path bound to a tower of confined even traces -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fjord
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

open Chessboard (Ker)
open Mooring (Pad Ceiling Control sumAll)
open Brook (zed)

def form (L h : ℝ) (W : Paths (k+1) j → Space → ℝ≥0∞)
    (hm : Measurable (Function.uncurry W)) : Ker (box L) :=
  ⟨kernel L h W,Fairway.kernel_meas hm L h⟩

def localForm (L h R s : ℝ) (o : Space) (W : Paths (k+1) j → Space → ℝ≥0∞)
    (hm : Measurable (Function.uncurry W)) := form L h _ (gate_meas hm L R s o)

lemma pad (hL : 0 < L) (hR : 0 < R) (hm : Measurable (Function.uncurry W)) (h s : ℝ)
    (o : Space) :
    Pad (localForm L h R s o W hm) (door L R o) (size R) := by
  refine ⟨door_meas ..,le_trans ?_ (door_size hL hR o),fun x y => ?_⟩
  · exact lintegral_mono fun x => mul_le_of_le_one_left' (door_fin ..)
  change door L R o x * kernel L h (gate L R s o W) x y = kernel L h (gate L R s o W) x y
  rw [gate_eq hm]
  unfold door disk
  split <;> simp

lemma ceiling (hL : 0 < L) (hR : 0 < R) (hT : 0 < T) (ht : 0 < t)
    (hl : 2*√t < L) (hu : t ≤ (k+1:ℕ)*(1/T))
    (hm : Measurable (Function.uncurry W)) (hw : ∀ X y, W X y ≤ 1) (hs : Sym L W)
    (s : ℝ) (o : Space) :
    let h := (1/T)/((j:ℝ)+1)
    Ceiling (localForm L h R s o W hm) (door L R o) (size R) (ENNReal.ofReal (Cabin.crest t)) := by
  intro h
  have hh : 0 < h := by unfold h;positivity
  refine ⟨pad hL hR hm h s o,Chessboard.Ker.ext (fun x y => gate_sym hL hm hs h R s o y x),
    (Fairway.basic hL hT (gate_le hw L R s o)).row,?_,ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩
  intro x y
  refine (Fairway.kernel_le hL hh (gate_le hw L R s o) x y).trans (Cabin.cap hl ht ?_ x y)
  rw [show duration h j = 1/T from Inshore.mesh_time hT j]
  exact hu

lemma size_height (hd : 0 < d) (hA : 0 < A) :
    size (A/√d) * ENNReal.ofReal (Cabin.crest (1/d)) = ENNReal.ofReal (64*A^3*Packing.K) := by
  rw [size,Cabin.crest,Real.sqrt_div zero_le_one,Real.sqrt_one,← ENNReal.ofReal_mul (by positivity)]
  congr 1;field_simp

end Bulk.Fjord
