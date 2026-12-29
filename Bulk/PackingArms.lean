module

public import Bulk.PackingShield
public import Bulk.PackingLaw
public import Bulk.ActivityExpand

/-! # Applying the integrated criterion to the interacting single-arm laws -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

open Activity ArmExpansion
variable {A τ C M δ q : ℝ} {k : ℕ}

theorem arm_bound (g : Guard v L ζ A) (d : Scales v B τ r C M)
    (e : Criteria B A ζ τ r C M δ q) (hk : (k:ℝ) ≤ M)
    (hh : 0 < h) (hs : 0 < s) (hB : 1 ≤ B)
    (hl : s^2/B ≤ (j+1:ℝ)*h) (hd : (j+1:ℝ)*h ≤ δ) (m : ℕ) :
    ArmBound L g.rep.measurable hh.le m s ζ j k q := by
  intro n G c a z hgood hsep hdeg
  let μ (i : G) := armLaw v L h m s Gᶜ c (a i) (z i)
  haveI (i : G) : IsProbabilityMeasure (μ i) := isProbabilityMeasure_armLaw _ _ _ _ _ _ _ _ _
  have hf : Family v L ζ A h B (fun i : G => a i) (fun i : G => z i) μ :=
    ⟨g,hh,fun i u hi => hsep i i.2 u u.2 (fun he => hi (Subtype.ext he)),
      fun i => arm_bridge g.rep hh hs hB hl (hgood i i.2).1 (hgood i i.2).2⟩
  exact hf.shield d hd e m (nearGraph L (21*s) fun i : G => a i)
    (fun i => le_trans (Nat.cast_le.mpr (hdeg i)) hk)

theorem expand (g : Guard v L ζ A) (d : Scales v B τ r C M)
    (e : Criteria B A ζ τ r C M δ (min q 1 / 3)) (hk : (k:ℝ) ≤ M)
    (hq : 0 < q) (hB : 1 ≤ B) (hd : (j+1:ℝ)*h ≤ δ) {N : ℕ} (hL : L = N*s)
    {ε η : ℝ} (hs : ArmScale false v N s h ζ B ε η m j) (G : Finset (Fin n)) :
    ∃ U, Survive.IsExpansion v (N*s) h m s ζ k q (j:=j) G U := by
  subst L
  apply Survive.integrated k q hq g.rep hs
  exact arm_bound g d e hk hs.step hs.side hB hs.time_lower hd m

end Bulk.Packing
