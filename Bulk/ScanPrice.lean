module

public import Bulk.VisitBoundBoxes
public import Bulk.Triangular

/-! # Two buffers leave Gaussian decay after testing one short flight -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}

open VisitBound

variable {k : ℕ} [NeZero k] {M : ℕ} {P u σ σ' δ : ℝ} {x x' a z b : Space}

lemma shell {U : Finset (Fin 3 → ZMod k)} (hL : 0 < L) (hs : 1 ≤ L/k)
    (ha : boxOf L k a ∈ U) (hz : ‖z-a‖ ≤ L/k)
    (hM : ∀ l, boxOf L k x ∈ boxNear l U → boxOf L k x' ∈ boxNear l U → M ≤ l) :
    (M:ℝ)^2 ≤ 2 * ‖a-x‖^2 + 2 * ‖x'-z‖^2 + 8 := by
  let d := max ‖a-x‖ ‖x'-z‖
  let l := ⌈d⌉₊
  have hd := Nat.le_ceil d
  have hl : d ≤ l * (L/k) := hd.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hs)
  have h₀ : boxOf L k a ∈ boxNear 0 U :=
    mem_boxNear.mpr ⟨_,ha,fun i => by simp⟩
  have h₁ : boxOf L k x ∈ boxNear l {boxOf L k a} :=
    boxOf_mem_of_norm_le hL (by rw [norm_sub_rev];exact (le_max_left _ _).trans hl)
  have h₂ : boxOf L k x' ∈ boxNear (1+l) {boxOf L k a} :=
    mem_boxNear_trans (boxOf_mem_of_norm_le hL ((le_max_right _ _).trans hl))
      (boxOf_mem_of_norm_le hL (R:=1) (by simpa using hz))
  have hu : M ≤ 1+l := hM _ (boxNear_mono (by omega : 0+l ≤ 1+l) U (mem_boxNear_trans h₁ h₀))
    (by simpa using mem_boxNear_trans h₂ h₀)
  have h₃ : (M:ℝ) ≤ 1 + (l:ℝ) := by exact_mod_cast hu
  have h₄ : (l:ℝ) < d+1 := Nat.ceil_lt_add_one (by unfold d; positivity)
  have h₅ : d^2 ≤ ‖a-x‖^2 + ‖x'-z‖^2 := by
    unfold d
    rcases le_total ‖a-x‖ ‖x'-z‖ with hh | hh <;>
      simp [max_eq_right, max_eq_left, hh] <;> positivity
  nlinarith [sq_nonneg (d-2),Nat.cast_nonneg (α:=ℝ) M]

lemma drift (ha : ‖z-a‖ ≤ s) (hs : s^2 ≤ P) :
    ‖x'-x‖^2 ≤ 5/2 * ‖a-x‖^2 + 5/2 * ‖x'-z‖^2 + 5*P := by
  have h₁ : ‖x'-x‖ ≤ ‖a-x‖ + ‖x'-z‖ + s := by
    have e := dist_triangle x' z x
    have f := dist_triangle z a x
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at e f
    linarith
  nlinarith [norm_nonneg (x'-x),sq_nonneg (‖a-x‖-‖x'-z‖),
    sq_nonneg (‖a-x‖+‖x'-z‖-4*s)]

lemma retain {A t D : ℝ} (ha : 0 ≤ A) (ht : 0 < t) (ht' : t ≤ 1) (hD : 3*t ≤ 2*D) :
    5/2*A/(8*D) + A/24 ≤ A/(4*t) := by
  have hd : 0 < D := by linarith
  have h₁ : 5/2*A/(8*D) ≤ 5/24*A/t := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left hD ha]
  have h₂ : A/24 ≤ A/24/t := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right (by positivity) ht')
  rw [show A/(4*t) = 5/24*A/t + A/24/t by ring]
  exact add_le_add h₁ h₂

end Bulk.Scan
