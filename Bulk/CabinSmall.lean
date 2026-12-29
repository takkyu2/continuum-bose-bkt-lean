module

public import Bulk.CabinCube

/-! # A density threshold for the positive expansion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Haven
variable [Fintype ι] [DecidableEq ι] {X Y : ι → Space} {G : SimpleGraph ι} {q : ℝ}


theorem small_rate (hc : 0 < C) (hb : 0 < B) (hδ : 0 < δ) (he : 0 < ε) (hu : 0 < u) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ {d b t T : ℝ}, 0 < d → d ≤ d₀ → 0 < T → (√T)^3 ≤ u*d →
      0 < t → t*d ≤ 1 → 0 < b → δ ≤ d*b^3 →
      Inward.rate C B b (1/T) t ≤ ε := by
  have hk := Packing.K_pos
  let α := ε / (C*B*B*(304*Packing.K))
  have hα : 0 < α := by unfold α;positivity
  obtain ⟨d₁,h₁,H₁⟩ := small_cube (show 0 < u^2 by positivity) hα
  obtain ⟨d₂,h₂,H₂⟩ := small_cube (show 0 < (1/δ)^2 by positivity) hα
  refine ⟨min d₁ d₂,by positivity,?_⟩
  intro d b t T hd hd' hT ht ht' htd hb' hδ'
  have h₃ := H₁ hd (le_min_iff.mp hd').1 ht' htd (thermal_cube hT hd hu ht)
  have h₄ := H₂ hd (le_min_iff.mp hd').2 ht' htd (spacing_cube hd hb' hδ hδ')
  calc
    _ = C*B*B*(48*Packing.K*(T*√t)+256*Packing.K*(1/b^2*√t)) := by
      unfold Inward.rate;rw [one_div,div_inv_eq_mul];ring
    _ ≤ C*B*B*(48*Packing.K*α+256*Packing.K*α) := by gcongr
    _ = ε := by unfold α;field_simp;ring

end Bulk.Cabin
