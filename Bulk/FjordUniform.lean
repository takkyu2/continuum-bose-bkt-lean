module

public import Bulk.FjordFee

/-! # Reflections of a translation invariant weighted open kernel -/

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

def Sym (L : ℝ) (W : Paths (k+1) j → Space → ℝ≥0∞) :=
  ∀ {o : Space} {X X' : Paths (k+1) j} {z z' : Space},
    Related L o X X' → Mirror L o z z' → W X' z' = W X z

def Uniform (L : ℝ) (K : Space → Space → ℝ≥0∞) :=
  ∀ {o y z y' z' : Space}, Mirror L o y y' → Mirror L o z z' → K y' z' = K y z

lemma cons (hy : Mirror L o y y') (Z : Fin n → Space) (i : Fin (n+1)) :
    Mirror L o ((Fin.cons y Z : Leg n) i) ((Fin.cons y' (fun a => flip L o (Z a)) : Leg n) i) := by
  cases i using Fin.cases with
  | zero => simpa using hy
  | succ i => simp only [Fin.cons_succ];exact reduced ..

lemma arc (hz : Mirror L o z z') (h : ℝ) (hp : ∀ i, Mirror L o (P i) (Q i)) :
    LoopBounds.arc L h h z' Q = LoopBounds.arc L h h z P := by
  unfold LoopBounds.arc LoopBounds.inner
  rw [heat (hp _) hz]
  exact congrArg (· * _) (prod_congr rfl fun i _ => heat (hp _) (hp _) h)

lemma uniform (hL : 0 < L) (h : ℝ) (hm : Measurable (Function.uncurry W)) (hs : Sym L W) :
    Uniform L (kernel L h W) := by
  intro o y z y' z' hy hz
  have hm' (z : Space) : Measurable fun w : Leg (Fairway.span k j) =>
      LoopBounds.arc L h h z w * W (blocks (width k j) w) z :=
    (measurable_arc L h h measurable_const measurable_id).mul
      (apply₂ hm (Canal.blocks_meas (width k j)) measurable_const)
  rw [Fairway.kernel_eq,Fairway.kernel_eq,bridge,bridge,Canal.start _ _ (hm' z'),
    Canal.start _ _ (hm' z)]
  have hmp : MeasurePreserving (fun X : Fin (Fairway.span k j) → Space => fun i => flip L o (X i))
      (Measure.pi fun _ => box L) (Measure.pi fun _ => box L) :=
    measurePreserving_pi (fun _ => box L) (fun _ => box L) (fun _ => preserved hL o)
  erw [← hmp.lintegral_comp ((hm' z').comp (f:=fun X => Fin.cons y' X) (by fun_prop))]
  refine lintegral_congr fun X => ?_
  have hx := cons hy X
  have he : Related L o (blocks (width k j) (Fin.cons y X))
      (blocks (width k j) (Fin.cons y' (fun i => flip L o (X i)))) := fun _ _ => hx _
  simp only [Function.comp_apply,hs he hz,arc hz h hx]

lemma Uniform.symm (h : Uniform L K₀) (y z : Space) : K₀ y z = K₀ z y := by
  exact h (o:=y+z) (by simpa using plain L (y+z) z) (by simpa using plain L (y+z) y)

lemma Uniform.row (h : Uniform L K₀) (hL : 0 < L) (hm : Measurable (Function.uncurry K₀))
    (y : Space) :
    ∫⁻ z, K₀ y z ∂box L = ∫⁻ z, K₀ 0 z ∂box L := by
  have hf : Measurable (K₀ 0) := apply₂ hm measurable_const measurable_id
  rw [← cell_flip hL y hf]
  exact lintegral_congr fun z => (h (by simpa using plain L y y) (reduced L y z)).symm

lemma Uniform.budget (h : Uniform L K₀) (hL : 0 < L) (hm : Measurable (Function.uncurry K₀)) :
    Fairway.Budget L K₀ (∫⁻ z, K₀ 0 z ∂box L) where
  row := fun y => (h.row hL hm y).le
  col := by
    intro y
    simp_rw [fun z => h.symm z y]
    exact (h.row hL hm _).le

end Bulk.Fjord
