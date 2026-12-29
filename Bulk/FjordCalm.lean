module

public import Bulk.FjordUniform

/-! # Mass of open paths with a uniform excursion cutoff -/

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

def mass (L h : ℝ) (G : Model (Leg j)) (q k : ℕ) :=
  ∫⁻ z, kernel L h (paid G q (k+1)) 0 z ∂box L

lemma paid_sym (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (q k j : ℕ) :
    Sym L (paid (gas hv hL hh j) q (k+1)) := fun hx _ => weight hv hL hh q hx _ _

lemma mass_budget (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (q k j : ℕ) :
    Narrows.Budget L T (mesh hv hL hT j) q (k+1)
      (mass L ((1/T)/(j+1)) (mesh hv hL hT j) q k) := by
  have hh : 0 < (1/T)/((j:ℝ)+1) := by positivity
  exact Uniform.budget (uniform hL ((1/T)/(j+1)) (Strait.paid_meas ..) (paid_sym hv hL hh q k j)) hL
    (Fairway.kernel_meas (Strait.paid_meas ..) _ _)

lemma mass_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (q k j : ℕ) :
    mass L ((1/T)/(j+1)) (mesh hv hL hT j) q k ≤ 1 :=
  (Fairway.basic hL hT (W:=paid (mesh hv hL hT j) q (k+1)) (Strait.paid_le _ _ _)).row 0

def calm (L s : ℝ) (W : Paths (k+1) j → Space → ℝ≥0∞) (X : Paths (k+1) j) (y : Space) :=
  if Canal.Escapes L s X y then 0 else W X y

lemma calm_meas (hm : Measurable (Function.uncurry W)) (L s : ℝ) :
    Measurable (Function.uncurry (calm L s W)) := by
  change Measurable (fun d : Paths (k+1) j × Space => calm L s W d.1 d.2)
  unfold calm
  refine Measurable.ite ?_ measurable_const hm
  have he : {d : Paths (k+1) j × Space | Canal.Escapes L s d.1 d.2} =
      {d | Function.uncurry (Fairway.far L s) d = 1} := by
    ext d
    simp [Fairway.far,Function.uncurry,flag]
  exact he.symm ▸ measurableSet_eq_fun (Fairway.far_meas ..) measurable_const

lemma calm_sym (hs : Sym L W) (s : ℝ) : Sym L (calm L s W) := by
  intro o X X' z z' hx hz
  simp only [calm,escape s hx hz,hs hx hz]

lemma calm_le (hw : ∀ X y, W X y ≤ 1) (L s : ℝ) (X : Paths (k+1) j) (y : Space) :
    calm L s W X y ≤ 1 := by unfold calm;split;exact zero_le_one;exact hw _ _

lemma cut (hm : Measurable (Function.uncurry W)) (hw : ∀ X y, W X y ≤ 1)
    (L s h : ℝ) (y z : Space) :
    kernel L h W y z ≤ kernel L h (calm L s W) y z + kernel L h (Fairway.far (k:=k) (j:=j) L s) y z := by
  have hf := (Fairway.carry_meas (calm_meas hm L s) L h z).comp
    (Canal.blocks_meas (width k j))
  unfold kernel Canal.law
  erw [← lintegral_add_left hf]
  refine lintegral_mono fun X => ?_
  simp only [Function.comp_apply,Fairway.carry,← mul_add]
  refine mul_le_mul_right ?_ _
  unfold calm Fairway.far flag
  split
  · rw [zero_add]; exact hw _ _
  rw [add_zero]

end Bulk.Fjord
