module

public import Bulk.LocalCharges

/-! # Turning a global penalty into a positive tilt -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal


open Removal

lemma interpolate {p F X Y Z : ℝ} (hp : 0 ≤ p) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (h : Z ≤ X ^ (p/(1+p)) * Y ^ (1/(1+p))) (he : X ≤ Real.exp (-F) * Z) :
    Real.exp (p*F) * Z ≤ Y := by
  rw [← Real.exp_log hx,← Real.exp_log hz,← Real.exp_log hy,
    ← Real.exp_mul,← Real.exp_mul,← Real.exp_add,Real.exp_le_exp] at h
  rw [← Real.exp_log hx,← Real.exp_log hz,← Real.exp_add,Real.exp_le_exp] at he
  rw [← Real.exp_log hz,← Real.exp_log hy,← Real.exp_add,Real.exp_le_exp]
  field_simp at h
  linarith only [h,mul_le_mul_of_nonneg_left he hp]

lemma compensate {L t p F : ℝ} {n : ℕ} (hL : 0 < L) (ht : 0 < t) (hp : 0 ≤ p)
    {U P : (Fin n → Space) → ℝ} (hU : IsPotential L U) (hP : IsPotential L P)
    (a : ℝ) (he : boseTrace L n (fun X => U X - (-a) * P X) t ≤
      Real.exp (-F) * boseTrace L n U t) :
    Real.exp (p*F) * boseTrace L n U t ≤
      boseTrace L n (fun X => U X - (p*a) * P X) t := by
  have hV (b : ℝ) : IsPotential L (fun X => U X - b * P X) :=
    isPotential_sub hU (isPotential_const_mul hP b)
  apply interpolate hp (boseTrace_pos hL (hV _) ht) (boseTrace_pos hL (hV _) ht)
    (boseTrace_pos hL hU ht) _ he
  let V : Fin 2 → (Fin n → Space) → ℝ :=
    ![fun X => U X - (-a) * P X, fun X => U X - (p*a) * P X]
  let θ : Fin 2 → ℝ := ![p/(1+p),1/(1+p)]
  have h := boseTrace_convex hL (U:=V) (fun i => by fin_cases i <;> exact hV _) ht
    (θ:=θ) (fun i => by fin_cases i <;> simp [θ] <;> positivity) (by
      simp [θ,Fin.sum_univ_two]
      field_simp
      ring)
  have h₀ : (fun X => ∑ i, θ i * V i X) = U := by
    funext X
    simp [θ,V,Fin.sum_univ_two]
    field_simp
    ring
  rw [h₀,Fin.prod_univ_two] at h
  exact h

end Bulk.Local
