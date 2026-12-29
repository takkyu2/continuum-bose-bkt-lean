module

public import Gas.Drift
public import Gas.Density

/-! # A sharp bound on the second moment of the total winding -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Disk

open Cut Limit

variable {ρ L t T : ℝ} {n : ℕ}

def second (ρ L t : ℝ) (X : Fin n → Plane) : ℝ≥0∞ :=
  ∑' g : Move n, lifted ρ L t X (move L g X) *
    ENNReal.ofReal ((∑ i, (g.shift i 0 : ℝ)) ^ 2)

theorem trace_second (hL : 0 < L) (ht : 0 < t) (ρ : ℝ) (n : ℕ) :
    (∫⁻ X, second ρ L t X ∂cellVol L n) = (n ! : ℝ≥0∞) *
      ENNReal.ofReal (closedSum L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2)
        (planeKernel (disk ρ) L t)) := by
  have := isFiniteMeasure_cellVol hL n
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hp := isDominated_planeKernel (ι := Fin n) (measurable_disk ρ) L ht
  have hm : ∀ g : Move n, Measurable fun X => lifted ρ L t X (move L g X) :=
    fun g => ((isFrame_closed hL n g.perm).measurable_kernel hp L g.shift).ennreal_ofReal
  rw [closedSum, ← inv_factorial_mul_ofReal, ← mul_assoc, ENNReal.mul_inv_cancel h0
    (ENNReal.natCast_ne_top _), one_mul,
    ← sum_tsum_lintegral (isFrame_closed hL n) hp hL ht isWeight_sq fun _ => sq_nonneg _]
  unfold second
  rw [lintegral_tsum fun g => ((hm g).mul_const _).aemeasurable, tsum_move]
  exact Finset.sum_congr rfl fun π _ => tsum_congr fun u => lintegral_mul_const _ (hm ⟨π,u⟩)

theorem exp_pair (x : ℝ) : 2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  have h : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    rcases le_total 0 (x / 2) with h|h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) _
    · have h' := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
      rw [Real.sinh_neg] at h'
      nlinarith
  have he := Real.cosh_two_mul (x / 2)
  rw [Real.cosh_sq, mul_div_cancel₀ _ two_ne_zero, Real.cosh_eq] at he
  linarith

theorem second_tilt (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (a : ℝ) (X : Fin n → Plane) :
    2 * symHeat ρ L t X X + ENNReal.ofReal ((a * L) ^ 2) * second ρ L t X ≤
      2 * ENNReal.ofReal (Real.exp (n * t * a ^ 2)) * symHeat ρ L t X X := by
  calc _ ≤ tilted ρ L t a X + tilted ρ L t (-a) X := by
        rw [symHeat, Block.mass, second, tilted, tilted, ← ENNReal.tsum_mul_left,
          ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun g => ?_
        let w := ∑ i, (g.shift i 0 : ℝ)
        have he : (2 : ℝ≥0∞) + ENNReal.ofReal ((a * L) ^ 2) * ENNReal.ofReal (w ^ 2) ≤
            ENNReal.ofReal (Real.exp (a * L * w)) + ENNReal.ofReal (Real.exp (-a * L * w)) := by
          have h := ENNReal.ofReal_le_ofReal (exp_pair (a * L * w))
          rw [ENNReal.ofReal_add (by norm_num) (sq_nonneg _), ENNReal.ofReal_ofNat,
            mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
            ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le] at h
          simpa only [neg_mul] using h
        rw [mul_comm 2, mul_left_comm (ENNReal.ofReal _), ← mul_add, ← mul_add]
        exact mul_le_mul_right he _
    _ ≤ _ := by
        have h := add_le_add (tilted_le hρ hL ht a X) (tilted_le hρ hL ht (-a) X)
        rw [neg_sq, ← two_mul, ← mul_assoc] at h
        exact h

theorem second_inequality (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (a : ℝ) (n : ℕ) :
    2 * closedSum L n (fun _ => 1) (planeKernel (disk ρ) L t) +
      (a * L) ^ 2 * closedSum L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel (disk ρ) L t) ≤
    2 * Real.exp (n * t * a ^ 2) * closedSum L n (fun _ => 1) (planeKernel (disk ρ) L t) := by
  have hk := isDominated_planeKernel (ι := Fin n) (measurable_disk ρ) L ht
  have hz := closedSum_nonneg (L := L) hk (fun _ => zero_le_one)
  have hv := closedSum_nonneg (L := L) hk (fun u => sq_nonneg (∑ i, (u i 0 : ℝ)))
  have h := le_trans (le_lintegral_add _ _) (lintegral_mono (μ := cellVol L n) (second_tilt hρ hL ht a))
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top),
    trace_second hL ht, trace_symHeat hL ht] at h
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [← ENNReal.mul_le_mul_iff_right h0 (ENNReal.natCast_ne_top _), mul_add, mul_left_comm,
    mul_left_comm (n ! : ℝ≥0∞) (ENNReal.ofReal _), mul_left_comm (n ! : ℝ≥0∞) (2 * _)]
  exact h

theorem quadratic_bound {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ a : ℝ, 2 * A + a ^ 2 * B ≤ 2 * Real.exp (C * a ^ 2) * A) : B ≤ 2 * C * A := by
  have ht : Tendsto (fun x : ℝ => C * x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (show ContinuousAt (fun x : ℝ => C * x ^ 2) 0 by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hb : Tendsto (fun x : ℝ => B * (1 - C * x ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    simpa using (tendsto_const_nhds (x := 1) |>.sub ht).const_mul B
  apply le_of_tendsto hb
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    self_mem_nhdsWithin] with a ha ha0
  have h0 : 0 < a := ha0
  have h1 : 0 < 1 - C * a ^ 2 := sub_pos.mpr ha
  have h2 := (h a).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_bound_div_one_sub_of_interval (by positivity) ha)
      (by norm_num : (0 : ℝ) ≤ 2)) hA)
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ h1] at h2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h0)
  linarith

theorem fraction_bounds (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    0 ≤ superfluidFraction (disk ρ) L T n ∧ superfluidFraction (disk ρ) L T n ≤ 1 := by
  have ht : 0 < 1 / T := one_div_pos.mpr hT
  have hZ := closed_pos hρ hL hT n
  let P := closedSum L n (fun _ => 1) (planeKernel (disk ρ) L (1 / T))
  let V := closedSum L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel (disk ρ) L (1 / T))
  have hP : 0 < P := hZ
  have hV : 0 ≤ V := closedSum_nonneg (isDominated_planeKernel (measurable_disk ρ) L ht)
    fun _ => sq_nonneg _
  rw [superfluidFraction_eq (measurable_disk ρ) hL hT n hZ]
  change 0 ≤ L ^ 2 * T / (2 * n) * (V / P) ∧ L ^ 2 * T / (2 * n) * (V / P) ≤ 1
  refine ⟨by positivity, ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  have h : L ^ 2 * V ≤ 2 * (n * (1 / T)) * P := by
    refine quadratic_bound hP.le (by positivity) fun a => ?_
    rw [← mul_assoc (a ^ 2), ← mul_pow]
    exact second_inequality hρ hL ht a n
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  field_simp at h ⊢
  linarith

end BoseGas2D.Gas.Disk
