module

public import BoseGas2D.Gas.DiskArea
public import BoseGas2D.Gas.GridGas
import Gas.Insert

/-!
# Adding a particle in the high-density gas

Uniform in the mesh, the height truncation, and the paths of the old
particles. The probability density of a marked free leg is exactly
constant. Summing the interaction over time therefore costs no power of
the number of time steps.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace BoseGas2D.Gas.Disk
open LoopBounds

theorem interaction_average {L h ρ : ℝ} (hL : 0 < L) (hh : 0 < h) (hρ : 0 < ρ)
    (m : ℕ) {j : ℕ} (y : Fin (j + 1) → Plane) :
    ∫⁻ w, blockKernel (hop L h) w w * ENNReal.ofReal (legEnergy (disk ρ) L h m w y)
      ∂cellLegs L j ≤
      (∫⁻ w, blockKernel (hop L h) w w ∂cellLegs L j) *
        ENNReal.ofReal ((j * h + h) * Real.pi / (ρ * L ^ 2)) := by
  let D := fun w : Fin (j + 1) → Plane => blockKernel (hop L h) w w
  let I := fun i => (unitDisk L (y i)).indicator (1 : Plane → ℝ≥0∞)
  let a := ENNReal.ofReal (h * (1 / ρ))
  have hD : Measurable D := (measurable_blockKernel L h (n := j)).comp
    (f := fun w => (w, w)) (measurable_id.prodMk measurable_id)
  have hI : ∀ i, Measurable fun w : Fin (j + 1) → Plane => D w * I i (w i) :=
    fun i => hD.mul ((measurable_indicator_unitDisk L (y i)).comp (measurable_pi_apply i))
  have hpt (w : Fin (j + 1) → Plane) :
      D w * ENNReal.ofReal (legEnergy (disk ρ) L h m w y) ≤
        ∑ i, a * (D w * I i (w i)) := by
    rw [legEnergy, ENNReal.ofReal_mul hh.le, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => ENNReal.toReal_nonneg), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hfin : min (disk ρ (torusNorm L (w i - y i))) (m : ℝ≥0∞) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top _))
    rw [ENNReal.ofReal_toReal hfin]
    refine (mul_le_mul_right (mul_le_mul_right (min_le_left _ _) _) _).trans_eq ?_
    dsimp only [a, I, disk]
    rw [ENNReal.ofReal_mul hh.le]
    by_cases hi : w i ∈ unitDisk L (y i)
    · rw [if_pos (show torusNorm L (w i - y i) ≤ 1 from hi), indicator_of_mem hi,
        Pi.one_apply]
      ring
    · rw [if_neg (show ¬ torusNorm L (w i - y i) ≤ 1 from hi), indicator_of_notMem hi]
      simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun i _ => (hI i).const_mul a, closed_mass hL hh]
  refine (Finset.sum_le_sum (g := fun _ => a * (pheat L (j * h + h) 0 *
    ENNReal.ofReal Real.pi)) fun i _ => ?_).trans_eq ?_
  · rw [lintegral_const_mul _ (hI i)]
    unfold D I
    rw [closed_mark hL hh i (measurable_indicator_unitDisk _ _)]
    exact mul_le_mul_right (mul_le_mul_right (lintegral_cell_unitDisk_le hL _) _) _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let q := pheat L (j * h + h) 0
  calc
    _ = q * (↑(j + 1 : ℕ) * a * ENNReal.ofReal Real.pi) := by unfold q; ring
    _ = q * (ENNReal.ofReal (L ^ 2) *
        ENNReal.ofReal ((j * h + h) * Real.pi / (ρ * L ^ 2))) := by
      congr 1
      unfold a
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      field_simp
    _ = _ := by unfold q; ring

/-- Upper bound for removing one particle when the actual density is at
most R times the target. It includes the heat trace normalization. -/
def insertionCost (ρ T R : ℝ) : ℝ :=
  4 * Real.pi * (1 / T) * R * ρ * Real.exp (R * Real.pi / T)

theorem cost_pos {ρ T R : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hR : 0 < R) :
    0 < insertionCost ρ T R := by unfold insertionCost; positivity

theorem ratio_one {ρ L T R : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T) (hR : 0 < R)
    (m j n : ℕ) (hn : ((n + 1 : ℕ) : ℝ) ≤ R * ρ * L ^ 2) :
    torusPart (disk ρ) L T m j n ≤
      ENNReal.ofReal (insertionCost ρ T R) * torusPart (disk ρ) L T m j (n + 1) := by
  let h := 1 / T / (j + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht : (j : ℝ) * h + h = 1 / T := by
    rw [← add_one_mul]
    unfold h; field_simp
  let M := blockKernel (hop L h) (m := j + 1)
  have hM : Measurable (Function.uncurry M) := measurable_blockKernel _ _
  have hmass : (∫⁻ w, M w w ∂cellLegs L j) = ENNReal.ofReal (L ^ 2) * pheat L (1 / T) 0 := by
    rw [closed_mass hL hh, ht]
  have hfin : (∫⁻ w, M w w ∂cellLegs L j) ≠ ∞ := by
    rw [hmass]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pheat_ne_top hL (by positivity) _)
  have hstep := insert_one hM (measurable_legEnergy (measurable_disk ρ) L h m j)
    (legEnergy_nonneg _ _ hh.le m) (legEnergy_comm _ _ _ m)
    hfin (b := (j * h + h) * Real.pi / (ρ * L ^ 2)) (by positivity)
    (interaction_average hL hh hρ m) n
  rw [hmass, ht] at hstep
  let c := (L ^ 2 * (4 * Real.pi * (1 / T))⁻¹) * Real.exp (-(R * Real.pi / T))
  have hc : 0 < c := by unfold c; positivity
  have hcoeff : ENNReal.ofReal c ≤ ENNReal.ofReal (L ^ 2) * pheat L (1 / T) 0 *
      ENNReal.ofReal (Real.exp (-(n * (1 / T * Real.pi / (ρ * L ^ 2))))) := by
    have hn' : (n : ℝ) ≤ R * ρ * L ^ 2 := by push_cast at hn; linarith
    unfold c
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (mul_le_mul_right le_pheat_zero _) (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans_eq ?_
    field_simp
  have he : c * insertionCost ρ T R = R * ρ * L ^ 2 := by
    unfold c insertionCost
    rw [Real.exp_neg]
    field_simp
  unfold torusPart
  rw [legKernel_eq_blockKernel hL hh]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top).mp
  refine ((mul_le_mul_left hcoeff _).trans hstep).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, he, ← ENNReal.ofReal_natCast]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hn) _

theorem ratio_many {ρ L T R : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T) (hR : 0 < R)
    (m j N : ℕ) (hn : (N : ℝ) ≤ R * ρ * L ^ 2) (k : ℕ) (hk : k ≤ N) :
    torusPart (disk ρ) L T m j (N - k) ≤
      ENNReal.ofReal (insertionCost ρ T R ^ k) * torusPart (disk ρ) L T m j N := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : N - (k + 1) + 1 = N - k := by omega
    have hn' : ((N - (k + 1) + 1 : ℕ) : ℝ) ≤ R * ρ * L ^ 2 :=
      le_trans (Nat.cast_le.mpr (by omega)) hn
    have h := ratio_one hρ hL hT hR m j _ hn'
    rw [he] at h
    rw [pow_succ', ENNReal.ofReal_mul (cost_pos hρ hT hR).le, mul_assoc]
    exact h.trans (mul_le_mul_right (ih (by omega)) _)

end BoseGas2D.Gas.Disk
