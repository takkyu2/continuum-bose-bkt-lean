module

public import Bulk.OpalLabels

/-! # Small cycles in a prescribed winding sector -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Opal
open MeasureTheory Set Classical Wire Agate Half Half.Flux Half.Fibre
open BoseGas2D.Gas (orbit)
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T A H ε η δ z h c M : ℝ} {n k : ℕ} {w : Wind}
variable {J : Type} [Fintype J] [DecidableEq J]
open Pearl

lemma hinge_error (hr : Ready v L T n w η) (he : 0 < η) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |label v L T n w (hinge z) - (1-z)^3/3| ≤ 12*η := by
  have aux (c : ℝ) (hc : -1/8 ≤ c) (hc' : c ≤ 1/8) :
      1/2 * label v L T n w (fun t => t) + c*label v L T n w (hinge z) ≤
        1/4+c*((1-z)^3/3) + η := by
    have hh := bound hr he (test_probe hz hc hc') (test_convex hz hc)
    rw [test_integral hz hz'] at hh
    rw [← Opal.scale,← Opal.scale,← Opal.add]
    exact hh
  have hl := hr.low
  exact abs_le.mpr ⟨by linarith [aux (-1/8) le_rfl (by norm_num)],
    by linarith [aux (1/8) (by norm_num) le_rfl]⟩

lemma large_mass (hr : Ready v L T n w η) (he : 0 < η) (hd : 0 < δ) (hd' : 3*δ ≤ 1)
    (herr : 48*η ≤ 2*δ^2*δ) :
    1-3*δ ≤ label v L T n w (tail δ) := by
  have h₀ := abs_le.mp (hinge_error hr he hd.le (by linarith))
  have h₁ := abs_le.mp (hinge_error hr he (z:=δ+δ) (by linarith) (by linarith))
  have h₂ := abs_le.mp (hinge_error hr he (z:=δ+2*δ) (by linarith) (by linarith))
  have hm := Opal.mono hr (f:=bump δ δ) (g:=fun x => 2*δ^2 * tail δ x)
    fun x => (sandwich hd x δ).2
  unfold bump at hm
  rw [Opal.add,Opal.add,Opal.scale,Opal.scale] at hm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*δ^2)
  linarith

theorem small (hr : Ready v L T n w η) (he : 0 < η) (hd : 0 < δ) (hd' : 3*δ ≤ 1)
    (herr : 48*η ≤ 2*δ^2*δ) :
    meanOn v L T {w} (fun π : Perm (Fin (n+1)) => PD.short (orbit π) δ) ≤ 3*δ := by
  linarith only [small_mean hr δ,large_mass hr he hd hd' herr]

lemma relax (hr : Ready v L T n w η) (h : η ≤ ε) : Ready v L T n w ε := by
  refine ⟨hr.rep,hr.side,hr.temp,hr.sector,(sub_le_sub_left h _).trans hr.low,fun F k a hf =>
    (hr.tests F k a hf).trans ?_⟩
  gcongr

end Bulk.Opal
