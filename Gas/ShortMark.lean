module

public import Gas.WindOrderTrace
public import Gas.Ratio
import BoseGas2D.Gas.ChainSums

/-! # The cost of a nonzero winding on a short cycle -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Record

open LoopChain Disk Limit Tag

variable {ρ L T D : ℝ} {n : ℕ}

def xwind (u : Fin 2 → ℤ) := (u 0 : ℝ)
def trunc (D : ℝ) (k : ℕ) : ℝ≥0∞ := if (k : ℝ) ≤ D then 1 else 0

def shortX (D : ℝ) : Obs n := fun π u =>
  if ∃ i, ((orbit π i).card : ℝ) ≤ D ∧ (∑ j ∈ orbit π i, u j 0) ≠ 0 then 1 else 0

theorem short_unit (D : ℝ) : UnitBound (shortX (n := n) D) := by
  intro π u; unfold shortX; split <;> simp

theorem short_le (D : ℝ) (π : Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :
    ENNReal.ofReal (shortX D π u) ≤ ∑ i, trunc D (orbit π i).card *
      ENNReal.ofReal (loopWind xwind i π u ^ 2) := by
  classical
  rw [shortX]
  split
  · rename_i h
    obtain ⟨i,hk,hn⟩ := h
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => trunc D (orbit π i).card * ENNReal.ofReal (loopWind xwind i π u ^ 2))
      (fun _ _ => zero_le) (Finset.mem_univ i))
    rw [trunc,if_pos hk,one_mul]
    have hee : loopWind xwind i π u = ((∑ j ∈ orbit π i, u j 0 : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      simp only [loopWind,xwind,orbit,Finset.sum_filter]
      <;> congr!
    rw [hee]
    apply ENNReal.ofReal_le_ofReal
    have hh := Int.one_le_abs hn
    have ha : (1:ℝ) ≤ |((∑ j ∈ orbit π i, u j 0 : ℤ) : ℝ)| := by exact_mod_cast hh
    simpa only [sq_abs] using one_le_pow₀ ha (n := 2)
  simp

def massSq (L T : ℝ) (k : ℕ) : ℝ := ∑' u : Fin 2 → ℤ,
  (u 0 : ℝ)^2 * heat (k * (1/T)) (period L u)

lemma massSq_nonneg (L : ℝ) (hT : 0 < T) (k : ℕ) : 0 ≤ massSq L T k :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (heat_nonneg (by positivity) _)

lemma loop_eq (hL : 0 < L) (hT : 0 < T) (j k : ℕ) :
    loopSecond (planeLegs L j) (liftKernel L (1/T/(j+1))) xwind (k+1) =
    ENNReal.ofReal (L^2 * massSq L T (k+1)) := by
  have hkb : 0 < ((k+1:ℕ) : ℝ) * (1/T) := by positivity
  unfold xwind
  rw [loopSecond_planeLegs hL (one_div_pos.mpr hT) j (k+1) (by omega),
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun u => mul_nonneg (sq_nonneg _) (heat_nonneg hkb.le _)) (summable_sq_mul_heat hL hkb),
      ← ENNReal.ofReal_mul (by positivity)]
  rfl

end BoseGas2D.Gas.Record
