module

public import Bulk.ActivityPositive
public import Bulk.ArmExpansionWeight

/-! # An interaction network of arms -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι : Type} [Fintype ι] [DecidableEq ι]
open ArmExpansion
variable {v : Space → ℝ≥0∞} {L h s t u ζ δ B ρ q : ℝ} {m n j : ℕ}

def legs (L : ℝ) (hv : Measurable v) (hh : 0 ≤ h) (m : ℕ)
    (μ : ι → Measure (Fin (j+1) → Space)) [∀ i, IsProbabilityMeasure (μ i)]
    (Γ : SimpleGraph ι) : Net ι (Fin (j+1) → Space) where
  μ := μ
  unit := fun i => inferInstance
  G := Γ
  d := edgeDefect v L h m
  dm := measurable_edgeDefect hv _ _ _
  dr := edgeDefect_mem v _ hh _
  dep := dependsOn_edgeDefect v _ _ _
  w := fun i x k y => if Γ.Adj i k then Real.exp (-legEnergy v L h m x y) else 1
  wm := by
    intro i x k
    by_cases ha : Γ.Adj i k
    · simp only [ha, if_true]
      exact ((measurable_legEnergy hv L h m j).comp
        (measurable_const.prodMk measurable_id)).neg.exp
    · simp only [ha,if_false];exact measurable_const
  wr := by
    intro i x k y
    split
    · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (legEnergy_nonneg _ _ hh _ _ _))⟩
    · exact ⟨zero_le_one,le_rfl⟩
  factor := by
    intro i k x
    simp [edgeDefect,edgeEnergy_mk]

def ArmBound (L : ℝ) (hv : Measurable v) (hh : 0 ≤ h) (m : ℕ)
    (s ζ : ℝ) (j K : ℕ) (q : ℝ) : Prop :=
  ∀ {n : ℕ} (G : Finset (Fin n)) (c : Fin n → Fin (j+1) → Space) (a z : Fin n → Space),
    (∀ i ∈ G, ‖z i - a i‖ ≤ 6 * s ∧ ENNReal.ofReal (heat ((j + 1) * h) (z i - a i) / 2) ≤
      armKernel v L h m s Gᶜ c (a i) (z i)) →
    (∀ i ∈ G, ∀ i' ∈ G, i ≠ i' →
      ζ < torusNorm L (a i - a i') ∧ ζ < torusNorm L (z i - z i')) →
    (∀ i : G, (nearGraph L (21 * s) fun i : G => a i).degree i ≤ K) →
    ∃ W, Shield (legs L hv hh m (fun i : G => armLaw v L h m s Gᶜ c (a i) (z i))
      (nearGraph L (21*s) fun i : G => a i)) q W

end Bulk.Activity
