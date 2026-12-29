module

public import Bulk.CanalArm

/-! # The diameter on the torus, including the terminal point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Canal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

def Wide (L s : ℝ) (z : Space) (w : Leg j) :=
  ∃ i i', s < torusNorm L (withEnd w z i - withEnd w z i')

def out (L s : ℝ) (z : Space) (w : Leg j) := Deck.flag (Wide L s z w)

lemma out_meas {D : Type*} [MeasurableSpace D] {f : D → Space} {g : D → Leg j}
    (hf : Measurable f) (hg : Measurable g) (L s : ℝ) :
    Measurable (fun d => out L s (f d) (g d)) := by
  unfold out Deck.flag Wide
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [Set.setOf_exists]
  refine MeasurableSet.iUnion fun i => ?_
  rw [Set.setOf_exists]
  refine MeasurableSet.iUnion fun u => ?_
  have hi := FreePaths.measurable_withEnd hg hf
  exact measurableSet_lt measurable_const ((Choice.measurable_torusNorm L).comp
    (f:=fun d => withEnd (g d) (f d) i - withEnd (g d) (f d) u)
    (((measurable_pi_apply i).comp hi).sub ((measurable_pi_apply u).comp hi)))

lemma wide_per (L s : ℝ) (z : Space) (w : Leg j) (a : Fin (j+1) → Fin 3 → ℤ) (u : Fin 3 → ℤ) :
    out L s (z+period L u) (fun i => w i+period L (a i)) = out L s z w := by
  have he : withEnd (fun i => w i+period L (a i)) (z+period L u) =
      fun i => withEnd w z i + period L ((Fin.snoc a u : Fin (j+2) → Fin 3 → ℤ) i) := by
    funext i
    cases i using Fin.lastCases <;>simp [withEnd]
  simp only [out,Wide,he,Choice.torusNorm_sub_period]

lemma fixed (L s : ℝ) (z : Space) (j : ℕ) : Invariant (j:=j) L (out L s z) :=
  fun w a => by simpa [period_zero] using wide_per L s z w a 0

lemma wide_le (L s : ℝ) (z : Space) (w : Leg j) :
    out L s z w ≤ {w : Leg j | withEnd w z ∈ {l : Fin (j+2) → Space | IsLong s l}}.indicator 1 w := by
  unfold out Deck.flag
  split
  · rename_i h
    obtain ⟨i,l,hi⟩ := h
    have he : IsLong s (withEnd w z) := ⟨i,l,hi.trans_le (by
      simpa [period_zero] using Choice.torusNorm_le L (withEnd w z i - withEnd w z l) 0)⟩
    rw [Set.indicator_of_mem (by exact he)];rfl
  exact zero_le

end Bulk.Canal
