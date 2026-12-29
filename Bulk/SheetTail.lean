module

public import Gas.TubeAxis
public import Bulk.SheetCost

/-! # Bounding the loss outside the central square using the second moment -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Phase Limit Disk Record Classical
open Bulk.RelayShift (price price_nn price_le price_meas near inside alpha alpha_pos)
variable {ρ L T D J : ℝ} {n : ℕ} {z : Plane} {w : Fin 2 → ℤ}

lemma scaled {F : Obs n} (h : Valid ρ L T F) (c : ℝ) :
    Valid ρ L T (fun π u => c * F π u) := by
  intro π
  exact ((h π).mul_left c).congr fun u => (mul_assoc ..).symm

lemma scale (F : Obs n) (c : ℝ) :
    boseMean ρ L T n (fun π u => c * F π u) = c * boseMean ρ L T n F := by
  unfold boseMean
  simp only [mul_assoc c,tsum_mul_left,← Finset.mul_sum]
  ring

def tail (D : ℝ) : Obs n := fun _ u => if |((∑ i, u i) 0:ℝ)| ≤ D then 0 else 1

lemma tail_unit (D : ℝ) : UnitBound (tail D (n:=n)) := by
  intro π u
  unfold tail
  split <;> simp

lemma tail_rot (D : ℝ) (π : Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :
    rot (tail D) π u = if |((∑ i, u i) 1:ℝ)| ≤ D then 0 else 1 := by
  have h : ∀ i, Turn.lifts n u i 0 = -u i 1 := fun i => rfl
  simp only [rot,tail,Finset.sum_apply,h,Finset.sum_neg_distrib,Int.cast_neg,abs_neg]

lemma tail_second (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    (hn : (n+1:ℝ) ≤ 2*ρ*L^2) (hD : 0 ≤ D) :
    D^2 * boseMean ρ L T (n+1) (tail D) ≤ 4*(ρ/T) := by
  let B : Obs (n+1) := fun _ u => (∑ i, (u i 0:ℝ))^2
  have hb : Valid ρ L T B := by
    intro π
    have ht := one_div_pos.mpr hT
    have := isFiniteMeasure_cellVol hL (n+1)
    exact (isFrame_closed hL _ π).summable_weight
      (isDominated_planeKernel (measurable_disk ρ) L ht) hL ht isWeight_sq
  rw [← scale]
  refine (monotone hρ hL hT (scaled ((tail_unit D).valid ρ hL hT) _) hb ?_).trans ?_
  · intro π u
    simp only [B,tail,Finset.sum_apply,Int.cast_sum]
    split
    · simp [sq_nonneg]
    next h =>
      rw [mul_one]
      exact (pow_le_pow_left₀ hD (not_le.mp h).le 2).trans_eq (sq_abs _)
  obtain ⟨_,_,_,he,⟨_,h⟩,_⟩ := gibbs hρ hL hT n
  rw [he] at h
  change L^2*T/(2*((n+1:ℕ):ℝ)) * boseMean ρ L T (n+1) B ≤ 1 at h
  push_cast at h
  field_simp at h ⊢
  nlinarith

end BoseGas2D.Gas.Sheet
