-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- The heat-trace calculation is adapted from IdealRegionSum.lean.
-- The selectable-slope argument and canonical estimates are new.
module

public import BoseGas2D.Gas.IdealRegionPeierls

/-!
# A canonical free-gas bound with a selectable particle cost

For small sectors use the free sum at fugacity exp(-1). Above A / a
the free loop recursion propagates an exponential majorant of slope a.
-/

public section
open MeasureTheory Set
open scoped ENNReal
namespace BoseGas2D.Gas.Disk
open IdealRegion LoopBounds

theorem geometric_cost {a : ℝ} (ha : 0 < a) (n : ℕ) :
    a * (∑ k ∈ Finset.Icc 1 n, Real.exp (-(a * k))) ≤ 1 - Real.exp (-(a * n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a)
      (Real.exp_pos (-(a * ((n + 1 : ℕ) : ℝ)))).le
    rw [← Real.exp_add, show a + -(a * ((n + 1 : ℕ) : ℝ)) = -(a * n) by push_cast; ring] at h
    linarith

theorem slow_majorant {y b : ℕ → ℝ} {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hy : ∀ i, 0 ≤ y i) (hb : ∀ k, 1 ≤ k → b k ≤ A)
    (hr : ∀ i : ℕ, i * y i = ∑ k ∈ Finset.Icc 1 i, b k * y (i - k))
    (hsmall : ∀ i, y i ≤ Real.exp (i + A)) (n : ℕ) :
    y n ≤ Real.exp (a * n + (1 + 1 / a) * A) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : (n : ℝ) ≤ A / a
    · refine (hsmall n).trans (Real.exp_le_exp.mpr ?_)
      rw [add_mul, one_mul, one_div, inv_mul_eq_div]
      linarith [show 0 ≤ a * n by positivity]
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) (not_le.mp hn)
    apply le_of_mul_le_mul_left _ hn0
    rw [hr]
    let Y := Real.exp (a * n + (1 + 1 / a) * A)
    have hY : 0 < Y := Real.exp_pos _
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 n, A * Y * Real.exp (-(a * k)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        rw [mul_assoc, show Y * Real.exp (-(a * k)) =
            Real.exp (a * ((n - k : ℕ) : ℝ) + (1 + 1 / a) * A) by
          unfold Y; rw [← Real.exp_add, Nat.cast_sub h2]; congr 1; ring]
        exact mul_le_mul (hb _ h1) (ih (n - k) (by omega)) (hy _) hA
      _ ≤ A * Y * (1 / a) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [le_div_iff₀ ha, mul_comm]
        linarith [geometric_cost ha n, Real.exp_pos (-(a * n))]
      _ = A / a * Y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (not_le.mp hn).le hY.le

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {M : S → S → ℝ≥0∞}

theorem free_individual (hM : Measurable (Function.uncurry M)) {f : S → ℝ≥0∞}
    (hf : Measurable f) {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (h : ∀ k, 1 ≤ k → loopTrace ν M f k ≤ ENNReal.ofReal A) (n : ℕ) :
    freePart ν M f n ≤ ENNReal.ofReal (Real.exp (a * n + (1 + 1 / a) * A)) := by
  have hl : ∀ k, 1 ≤ k → loopTrace ν M f k ≠ ∞ := fun k hk =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h k hk)
  have hZ := freePart_ne_top hM hf hl
  rw [← ENNReal.ofReal_toReal (hZ n)]
  refine ENNReal.ofReal_le_ofReal (slow_majorant (b := fun k => (loopTrace ν M f k).toReal)
    (y := fun i => (freePart ν M f i).toReal) hA ha (fun _ => ENNReal.toReal_nonneg)
    (fun k hk => ENNReal.toReal_le_of_le_ofReal hA (h k hk)) (fun i => ?_) (fun i => ?_) n)
  · have hr := congrArg ENNReal.toReal (freePart_recursion (ν := ν) hM hf i)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum fun k hk =>
      ENNReal.mul_ne_top (hl k (Finset.mem_Icc.1 hk).1) (hZ _)] at hr
    simpa only [ENNReal.toReal_mul] using hr
  · have h1 := (Finset.single_le_sum (f := fun j : ℕ =>
      ENNReal.ofReal (Real.exp (-j)) * freePart ν M f j)
      (fun _ _ => zero_le) (Finset.self_mem_range_succ i)).trans
      (sum_freePart_le hM hf hA h (i + 1))
    have h2 := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at h2
    exact h2

theorem ideal_individual {L t a : ℝ} (hL : 0 < L) (ht : 0 < t) (ha : 0 < a)
    {D : Set Plane} (hD : MeasurableSet D) (n : ℕ) :
    boseRegion L n D 0 t ≤ ENNReal.ofReal (Real.exp (a * n +
      (1 + 1 / a) * (4 * (volume (D ∩ cell L)).toReal * (1 / t + 1 / L ^ 2)))) := by
  refine (boseRegion_le_freePart hL ht hD n).trans ?_
  have hV : volume (D ∩ cell L) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [volume_cell hL]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have hM : Measurable (Function.uncurry (hop L t)) := measurable_hop L t measurable_fst measurable_snd
  refine free_individual hM measurable_const (by positivity) ha (fun k hk => ?_) n
  refine (loopTrace_region_le hL ht D hk).trans ?_
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k * t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (le_mul_of_one_le_left ht.le hk')
  calc volume (D ∩ cell L) * pheat L (k * t) 0
      ≤ ENNReal.ofReal (volume (D ∩ cell L)).toReal * ENNReal.ofReal (4 * (t⁻¹ + (L ^ 2)⁻¹)) := by
        rw [ENNReal.ofReal_toReal hV]
        gcongr
        refine (pheat_zero_le' hL (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        congr 1
        rw [one_div, one_div]
        ring

end BoseGas2D.Gas.Disk
