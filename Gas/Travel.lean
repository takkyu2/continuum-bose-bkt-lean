module

public import BoseGas2D.Gas.ChoicePiece
public import BoseGas2D.Gas.ArmDefs

/-! # The transport of each particle with an arbitrary cochain on pairs of cells -/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ENNReal

namespace BoseGas2D.Gas
open Planar Phase Choice

namespace Test

variable {ι : Type} [Fintype ι] {N M : ℕ} [NeZero N] (obs : Test M)

def site (N : ℕ) (s : ℝ) (x : Plane) : Vertex N := boxClass N (squareOf s x)

def route (N : ℕ) [NeZero N] (s : ℝ) (a : ι → Fin 2 → ℤ) (y : ι → Plane) : ℝ :=
  ∑ i, obs.jump (boxClass N (a i)) (site N s (y i))

def score (N : ℕ) [NeZero N] (s L : ℝ) (a : ι → Fin 2 → ℤ) (y : ι → Plane) : ℝ :=
  (∑ i, obs.coord (y i) / L) + obs.route N s a y

theorem square_meas (s : ℝ) : Measurable (squareOf s) := by
  unfold squareOf
  exact measurable_pi_iff.2 fun l => Int.measurable_floor.comp (by fun_prop)

@[fun_prop] theorem measurable_score (s L : ℝ) (a : ι → Fin 2 → ℤ) :
    Measurable (obs.score N s L a) := by
  unfold score route site
  refine Measurable.add (by fun_prop) (Finset.measurable_fun_sum _ fun i _ => ?_)
  exact (measurable_of_countable (fun q => obs.jump (boxClass N (a i)) (boxClass N q))).comp
    ((square_meas s).comp (measurable_pi_apply i))

theorem across (m : Mask N) (c : Coins N M) :
    (∑ k : Kept m M, obs.jump k.1.1.1 (cellOf c k)) = lineSum obs.marked (current m c) := by
  unfold cellOf
  rw [sum_kept m fun e j => obs.jump e.1 (endOf e (c e j)),lineSum]
  refine sum_congr rfl fun e _ => ?_
  cases h : m e
  · simp only [Bool.false_eq_true, if_false,current,h,Int.cast_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    cases c e j <;> simp [endOf,marked,obs.still]
  · simp [current,h]

end Test

namespace Choice.IsPiece
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N M K : ℕ} {m : Mask N} [NeZero N]
  {s r₀ τ η : ℝ} {P : Vertex N → Set Plane} {h f : ι → Plane → ℝ≥0∞}
  {a : ι → Fin 2 → ℤ} {κ : Kept m M ↪ ι} (H : IsPiece K s r₀ τ η P h f a κ)
include H

theorem at_site {c : Coins N M} {y : ι → Plane}
    (hy : coinDensity s r₀ P f a κ c y ≠ 0) (k : Kept m M) :
    Test.site N s (y (κ k)) = cellOf c k := by
  have hp : placed s P κ f (place κ a c) (κ k) (y (κ k)) ≠ 0 := by
    intro hz
    apply hy
    unfold coinDensity exclusionDensity
    split
    · exact prod_eq_zero (mem_univ _) hz
    · rfl
  rw [placed_apply] at hp
  have hc := core_subset_cell H.range (H.shape.subset _ (block_ne_zero hp))
  have he : squareOf s (y (κ k)) = place κ a c k :=
    funext ((LoopBounds.mem_cell_sub_period_iff H.side _ _).mp hc)
  rw [Test.site,he,H.boxClass_place]

theorem route_change (obs : Test M) {c c' : Coins N M} {y y' : ι → Plane}
    (hy : coinDensity s r₀ P f a κ c y ≠ 0) (hy' : coinDensity s r₀ P f a κ c' y' ≠ 0)
    (he : ∀ i ∉ Set.range κ, y' i = y i) :
    obs.route N s a y' - obs.route N s a y =
      lineSum obs.marked (current m c') - lineSum obs.marked (current m c) := by
  rw [Test.route,Test.route,← sum_sub_distrib,← obs.across,← obs.across,← sum_sub_distrib]
  rw [← sum_subset (subset_univ (univ.map κ)),sum_map]
  · exact sum_congr rfl fun k _ => by rw [H.at_site hy, H.at_site hy', H.anchor]
  · intro i _ hi
    have hi' : i ∉ Set.range κ := by simpa using hi
    rw [he i hi',sub_self]

end Choice.IsPiece
end BoseGas2D.Gas
