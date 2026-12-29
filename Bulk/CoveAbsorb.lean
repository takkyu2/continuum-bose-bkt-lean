module

public import Bulk.CoveCap
public import Bulk.CoveGrid

/-! # One-step absorption of the free first moment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

def unitCost (A : ℝ) := 1 / (1+9*A)

lemma unitCost_pos (ha : 0 < A) : 0 < unitCost A := by unfold unitCost; positivity

lemma absorb_real (ha : 0 < A) (hw : w ≤ A) (hu : w ≤ u) (hw' : 0 ≤ w) :
    Real.exp (-u) + unitCost A * (w+(1-Real.exp (-u))*(8*A)) ≤ 1 := by
  have hx : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he : Real.exp (-u) * (1+w) ≤ 1 := by
    rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    linarith [Real.add_one_le_exp u]
  rw [unitCost,one_div,inv_mul_eq_div,add_comm,← le_sub_iff_add_le,
    div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hx)]

lemma absorb (ha : 0 < A) (hw : w ≤ A) (hu : w ≤ u) (hw' : 0 ≤ w)
    {P R D : ℝ≥0∞} (hD : D ≤ ENNReal.ofReal (8*A) * P)
    (hR : R + ENNReal.ofReal (unitCost A) * D ≤ P) :
    ENNReal.ofReal (Real.exp (-u)) * R + ENNReal.ofReal (unitCost A) *
      (ENNReal.ofReal w * P + D) ≤ P := by
  let a := ENNReal.ofReal (unitCost A)
  let e := ENNReal.ofReal (Real.exp (-u))
  let d := ENNReal.ofReal (1-Real.exp (-u))
  have hd : 0 ≤ 1-Real.exp (-u) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h₁ : e+d = 1 := by
    unfold e d
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le hd,add_sub_cancel,ENNReal.ofReal_one]
  have h₂ : e+a*(ENNReal.ofReal w+d*ENNReal.ofReal (8*A)) ≤ 1 := by
    unfold e a d
    rw [← ENNReal.ofReal_mul hd,← ENNReal.ofReal_add hw' (by positivity),
      ← ENNReal.ofReal_mul (unitCost_pos ha).le,← ENNReal.ofReal_add (Real.exp_pos _).le
        (by have := unitCost_pos ha; positivity),ENNReal.ofReal_le_one]
    exact absorb_real ha hw hu hw'
  calc
    _ = e*(R+a*D) + a*(ENNReal.ofReal w*P+d*D) := by
      change e*R + a*(ENNReal.ofReal w*P+D) = _
      calc
        _ = e*R + a*(ENNReal.ofReal w*P+(e+d)*D) := by rw [h₁,one_mul]
        _ = _ := by ring
    _ ≤ e*P + a*(ENNReal.ofReal w*P+d*(ENNReal.ofReal (8*A)*P)) := by gcongr
    _ = (e+a*(ENNReal.ofReal w+d*ENNReal.ofReal (8*A)))*P := by ring
    _ ≤ P := (mul_le_mul_left h₂ P).trans_eq (one_mul _)

end Bulk.Cove
