module

public import Bulk.SurfsideExposure

/-! # Displacing a separated family by the range of the potential -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surfside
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

lemma pointwise (hv : IsRepulsive v) (hL : 0 < L) (x y : Space) :
    potential v L (Kernel.cutoff hv hL) x y = pairValue v L (x-y) := by
  have h : pairValue v L (x-y) ≤ (Kernel.cutoff hv hL : ℝ≥0∞) :=
    (has_height hv hL).choose_spec _
  rw [potential,min_eq_left h,ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) h)]

lemma point_mass (hv : IsRepulsive v) (hL : 0 < L) (y : Space) :
    (∫⁻ z in cell L, potential v L (Kernel.cutoff hv hL) z y) = ENNReal.ofReal (strength v) := by
  simp_rw [pointwise hv hL]
  exact pair_integral hv hL _

omit [Fintype ι] [DecidableEq ι] in
lemma Spaced.move (hs : Spaced L (2*b) S P₀) (hr : 2*R ≤ b)
    (hp : ∀ i, torusNorm L (P₁ i-P₀ i) ≤ R) : Spaced L b S P₁ := by
  intro i hi w hw h
  have hh := hp i
  rw [Choice.torusNorm_sub_comm] at hh
  linarith only [hs i hi w hw h,hh,hp w,hr,
    Cabin.triangle L (P₀ i) (P₁ i) (P₀ w),Cabin.triangle L (P₁ i) (P₁ w) (P₀ w)]

omit [Fintype ι] [DecidableEq ι] in
lemma average (hv : IsRepulsive v) (hL : 0 < L) (hg : Guard v C R)
    (S : Finset ι) (P₀ : ι → Space) (f : ι → Space → ℝ≥0∞)
    (hf : ∀ Z : ι → Space, (∀ i, torusNorm L (Z i-P₀ i) ≤ R) → ∑ i ∈ S, f i (Z i) ≤ U) :
    (∑ i ∈ S, ∫⁻ z in cell L, potential v L (Kernel.cutoff hv hL) z (P₀ i) * f i z) ≤
      ENNReal.ofReal (strength v) * U := by
  classical
  let A (i : ι) := {z : Space // torusNorm L (z-P₀ i) ≤ R}
  let W := (i : ι) → A i
  let g (i : ι) (Z : W) := f i (Z i).1
  have hr (i : ι) : torusNorm L (P₀ i - P₀ i) ≤ R := by
    refine (Choice.torusNorm_le _ _ 0).trans ?_
    simpa only [period_zero,sub_self,add_zero,norm_zero] using hg.radius.le
  let Z₀ : W := fun i => ⟨P₀ i,hr i⟩
  have hm (X Y : W) : ∃ Z : W, ∀ i, g i X ≤ g i Z ∧ g i Y ≤ g i Z := by
    refine ⟨fun i => if g i X ≤ g i Y then Y i else X i,fun i => ?_⟩
    by_cases h : g i X ≤ g i Y
    · simpa only [g,ite_eq_left h] using And.intro h (le_refl (g i Y))
    simpa only [g,ite_eq_right h] using And.intro (le_refl (g i X)) (le_of_not_ge h)
  have hs : ∑ i ∈ S, ⨆ Z : W, g i Z ≤ U := by
    rw [ENNReal.finsetSum_iSup hm]
    exact iSup_le fun Z => hf (fun i => (Z i).1) (fun i => (Z i).2)
  refine le_trans ?_ (mul_le_mul_right hs _)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hmeas : Measurable fun z => potential v L (Kernel.cutoff hv hL) z (P₀ i) :=
    Anchor.apply₂ (potential_meas hv.measurable _ _) measurable_id measurable_const
  rw [← point_mass hv hL (P₀ i),← lintegral_mul_const _ hmeas]
  refine lintegral_mono fun z => ?_
  by_cases h : torusNorm L (z-P₀ i) ≤ R
  · refine mul_le_mul_right (le_iSup_of_le (f:=g i) (update Z₀ i (⟨z,h⟩ : A i)) ?_) _
    simp [g]
  simp [pointwise hv hL,hg.far _ _ (lt_of_not_ge h)]

end Bulk.Surfside
