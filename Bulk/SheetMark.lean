module

public import Bulk.SheetTail

/-! # A test with only one charged point inside the central square -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Phase Limit Disk Record Classical
open Bulk.RelayShift (price price_nn price_le price_meas near inside alpha alpha_pos)
variable {ρ L T D J : ℝ} {n : ℕ} {z : Plane} {w : Fin 2 → ℤ}

def mark (w : Fin 2 → ℤ) : Obs n := fun _ u => if ∑ i, u i = w then 1 else 0

lemma mark_unit (w : Fin 2 → ℤ) : UnitBound (mark w (n:=n)) := by
  intro π u
  unfold mark
  split <;> simp

lemma inside_embed (h : ∀ i, |(w i:ℝ)| ≤ D) : inside D (embed w) := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · change |((0:ℤ):ℝ)| ≤ D
    simpa using (abs_nonneg _).trans (h 0)

def readout (z : Plane) (w : Fin 2 → ℤ) (D J : ℝ) : Obs n :=
  fun _ u => toll z w D J (projected z u)

lemma read_valid (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (hJ : 0 ≤ J) :
    Valid ρ L T (readout z w D J (n:=n)) := by
  intro π
  have ht := one_div_pos.mpr hT
  have := isFiniteMeasure_cellVol hL n
  refine (isFrame_closed hL n π).summable_weight (φ:=readout z w D J π)
    (isDominated_planeKernel (measurable_disk ρ) L ht) hL ht ?_
  refine ⟨(1+J)/alpha^2,by positivity,fun u => ?_⟩
  unfold readout toll
  rw [abs_of_nonneg (div_nonneg (price_nn hJ _) (sq_nonneg _))]
  exact (div_le_div_of_nonneg_right (price_le hJ _) (sq_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_windFactor _))

lemma charge_le (hz : Function.Injective (code z)) (w : Fin 2 → ℤ)
    (D J : ℝ) (π : Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :
    alpha^2 * readout z w D J π u ≤
      ((tail D + rot (tail D)) : Obs n) π u + J * mark w π u := by
  have hα := alpha_pos
  simp only [readout,toll,shift_code,mul_div_cancel₀ _ (by positivity : alpha^2 ≠ 0),
    price,pad_code,hz.eq_iff,Pi.add_apply,tail_rot,mark]
  refine add_le_add ?_ (by split <;> simp)
  unfold tail
  split
  · split <;> split <;> norm_num
  next h =>
    split <;> split <;> try norm_num
    rename_i h₀ h₁
    refine (h ⟨embed (∑ i, u i),inside_embed ?_,pad_code _ _⟩).elim
    intro i
    fin_cases i
    · exact h₀
    · exact h₁

end BoseGas2D.Gas.Sheet
