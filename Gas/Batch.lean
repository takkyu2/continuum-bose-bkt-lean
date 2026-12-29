module

public import Gas.CycleRatio

/-!
# The cost of an arbitrary number of particles

Remove blocks of floor(ρ) particles and one remainder. The small additive
error is paid once even if the number of particles is extensive.
-/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace BoseGas2D.Gas.Disk

variable [ThermalWindow]

theorem cycleCost_le {ρ T α : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (ht : T ≤ energyUnit)
    (hα : 0 < α) (hs : 768 ≤ (α / energyUnit) ^ 3 * ρ) (k : ℕ) (hk : 1 ≤ k) (hkρ : (k : ℝ) ≤ ρ) :
    cycleCost ρ T k ≤ Real.exp (34 / T * k + α / T * ρ) := by
  have hunit := energyUnit_pos
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hπ := Real.pi_lt_four.le
  have hp : 128 * ρ ^ 2 ≤ Real.exp (α / energyUnit * ρ) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (α / energyUnit * ρ) (by positivity) 3)
    generalize α / energyUnit = z at *
    norm_num [Nat.factorial]
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ρ)]
  have hβ : 1 / T ≤ Real.exp (1 / T) := by linarith [Real.add_one_le_exp (1 / T)]
  calc
    cycleCost ρ T k ≤ 4 * 4 * (ρ * (1 / T)) * 8 * ρ * Real.exp (33 * k / T) := by
      unfold cycleCost; gcongr
    _ = 128 * ρ ^ 2 * (1 / T) * Real.exp (33 * k / T) := by ring
    _ ≤ Real.exp (α / energyUnit * ρ) * Real.exp (1 / T) * Real.exp (33 * k / T) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ α * ρ by positivity), mul_le_mul_of_nonneg_left hk1 hunit.le]

def cutoff (ε : ℝ) : ℝ := min (1 / 4) ((min ε 1 / energyUnit) ^ 3 / 768)

theorem cutoff_pos {ε : ℝ} (hε : 0 < ε) : 0 < cutoff ε := by have := energyUnit_pos; unfold cutoff; positivity

theorem batch {ρ T ε L : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hρ1 : 1 / ρ < cutoff ε)
    (hT : 0 < T) (ht : T ≤ energyUnit) (hL : 0 < L) (m n : ℕ) (hn : (n : ℝ) ≤ 8 * ρ * L ^ 2)
    (i : ℕ) (hi : i ≤ n) :
    fieldTrace (disk ρ) L T m (n - i) 0 ≤
      Real.exp (256 / T * i + ε / T * ρ) * fieldTrace (disk ρ) L T m n 0 := by
  let Z := fun j => fieldTrace (disk ρ) L T m j 0
  have hZ : ∀ j, 0 < Z j := canonical_pos (measurable_disk ρ) hL hT m
  let α := min ε 1
  have hα : 0 < α := lt_min hε one_pos
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hρ1
  rw [div_lt_iff₀ hρ] at h1 h2
  have hr : 4 ≤ ρ := by linarith
  have hs : 768 ≤ (α / energyUnit) ^ 3 * ρ := by unfold α; linarith
  have step (j k : ℕ) (hj : j ≤ n) (hk : 1 ≤ k) (hkρ : (k : ℝ) ≤ ρ) (hkj : k ≤ j) :
      Z (j - k) ≤ Real.exp (34 / T * k + α / T * ρ) * Z j := by
    have h3 : (j : ℝ) ≤ 8 * ρ * L ^ 2 := le_trans (Nat.cast_le.mpr hj) hn
    have h4 := canonical_cycle hρ hL hT m (j - k) k hk hkρ (by rwa [Nat.sub_add_cancel hkj])
    rw [Nat.sub_add_cancel hkj] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right (cycleCost_le hρ hT ht hα hs k hk hkρ) (hZ j).le)
  change Z (n - i) ≤ _ * Z n
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi0 : i = 0
    · subst i
      simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, zero_add]
      exact le_mul_of_one_le_left (hZ n).le (Real.one_le_exp (by positivity))
    by_cases hiρ : (i : ℝ) ≤ ρ
    · refine (step n i le_rfl (by omega) hiρ hi).trans ?_
      have ha : α ≤ ε := min_le_left _ _
      have := hZ n
      gcongr
      norm_num
    · let k := ⌊ρ⌋₊
      have hkρ : (k : ℝ) ≤ ρ := Nat.floor_le hρ.le
      have hrk : ρ < (k : ℝ) + 1 := Nat.lt_floor_add_one ρ
      have hk : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
      have hki : k < i := Nat.cast_lt.mp (hkρ.trans_lt (not_le.mp hiρ))
      have h3 := step (n - (i - k)) k (Nat.sub_le _ _) hk hkρ (by omega)
      rw [show n - (i - k) - k = n - i by omega] at h3
      refine (h3.trans (mul_le_mul_of_nonneg_left (ih (i - k) (by omega) (by omega))
        (Real.exp_pos _).le)).trans ?_
      rw [← mul_assoc, ← Real.exp_add, Nat.cast_sub hki.le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hZ n).le
      field_simp
      linarith [mul_le_mul_of_nonneg_right (show α ≤ 1 from min_le_right _ _) hρ.le]

end BoseGas2D.Gas.Disk

namespace BoseGas2D.Gas

variable [ThermalWindow]

/-- Choose the error first. The slope is independent of the error. -/
theorem exists_insertion_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ ε, 0 < ε → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
      ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T →
      ∀ (L : ℝ) (m n : ℕ), 1 ≤ L → (n : ℝ) ≤ 8 * ρ * L ^ 2 → ∀ i ≤ n,
        fieldTrace (disk ρ) L T m (n - i) 0 ≤
          Real.exp (C * energyScale ρ / T * i + ε * energyScale ρ / T * ρ) *
            fieldTrace (disk ρ) L T m n 0 := by
  refine ⟨1, one_pos, fun ε hε =>
    ⟨Disk.cutoff (ε * 256), Disk.cutoff_pos (by positivity), fun ρ T hρ hρ1 hlow =>
      fun L m n hL hn i hi => ?_⟩⟩
  have hunit := energyUnit_ge
  have hT := hlow.1
  have hL0 := one_pos.trans_le hL
  refine (Disk.batch (by positivity) hρ hρ1 hT (by linarith [hlow.2]) hL0 m n hn i hi).trans ?_
  rw [one_mul, energyScale]
  have hz := (Disk.canonical_pos (Disk.measurable_disk ρ) hL0 hT m n).le
  gcongr

end BoseGas2D.Gas
