-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the unit disk project. Vector twists and comparison at every angle.
module

public import Gas.Contract
public import BoseGas2D.Planar.Currents
public import BoseGas2D.Planar.Winding

/-! # Probing a current with an arbitrary real edge field -/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate

namespace BoseGas2D.Gas.Phase

open Planar Currents

variable {n M : ℕ} [NeZero n]

/-- Angles in this section are measured in turns. -/
def step (z : Plane) (e : Edge n) : ℝ :=
  match e.2 with
  | .east => z 0 / n
  | .north => z 1 / n

def flux (z : Plane) (X : Edge n → ℤ) : ℝ := ∑ e, step z e * X e

def wave (r : ℝ) : ℂ := eTurn ((-r : ℝ) : UnitAddCircle)

theorem norm_wave (r : ℝ) : ‖wave r‖ = 1 := norm_eTurn _

theorem wave_add (r s : ℝ) : wave (r+s) = wave r * wave s := by
  rw [wave,wave,wave, ← eTurn_add, ← AddCircle.coe_add]
  congr 2; ring

def ph (z : Plane) (m : Mask n) (l : Coins n M) := wave (flux z (current m l))

def field (n : ℕ) (z : Plane) (e : Edge n) := (step z e : UnitAddCircle)

omit [NeZero n] in
theorem roll (z : Plane) : curl (field n z) = 0 := by funext; simp [curl, field, step]

theorem around (z : Plane) : ∑ e, circuit n e • field n z e = (z 0 : UnitAddCircle) := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [sum_circuit_smul]
  simp only [field,step, sum_const, card_univ, ZMod.card, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  field_simp

def lineSum (z : Edge n → ℝ) (X : Edge n → ℤ) : ℝ := ∑ e, z e * X e

def line (z : Edge n → ℝ) (m : Mask n) (l : Coins n M) := wave (lineSum z (current m l))

def readField (z : Edge n → ℝ) (e : Edge n) := (z e : UnitAddCircle)

theorem pair_field (X : Edge n → ℤ) (z : Edge n → ℝ) :
    ∑ e, X e • readField z e = (lineSum z X : UnitAddCircle) := by
  have h := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
    (fun e : Edge n => z e * X e) Finset.univ
  refine Eq.trans (sum_congr rfl fun e _ => ?_) h.symm
  rw [readField, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  exact congrArg (fun r : ℝ => (r : UnitAddCircle)) (mul_comm _ _)

theorem density (m : Mask n) (θ : Vertex n → UnitAddCircle) (z : Edge n → ℝ)
    (y : Edge n → Fin M → UnitAddCircle) :
    ∏ e, ∏ j, (1 + (eTurn (y e j - seen (m e) (grad θ e + readField z e))).re) =
      (total n M)⁻¹ * ‖∑ l : Coins n M,
        line z m l * bitChar l y * char (divergence (current m l)) θ‖ ^ 2 := by
  rw [density_eq (fun e => seen (m e) (grad θ e + readField z e)) y, total]
  congr 3
  refine sum_congr rfl fun l _ => ?_
  have he : eTurn (-∑ e, (∑ j, if l e j then (1 : ℤ) else 0) •
      seen (m e) (grad θ e + readField z e)) =
      line z m l * char (divergence (current m l)) θ := by
    rw [sum_smul_seen m l (fun e => grad θ e + readField z e), line,wave,char,← eTurn_add]
    congr 1
    simp only [smul_add,sum_add_distrib]
    rw [sum_smul_grad, pair_field, AddCircle.coe_neg]
    abel
  rw [he]; ring

variable [NeZero M]

/-- The same bounded test of the data works for all twists. -/
theorem formula (m : Mask n) {W : (Edge n → UnitAddCircle) → ℂ} (hW : Measurable W)
    (hW1 : ∀ Y, ‖W Y‖ ≤ 1) :
    ∃ T : (Edge n → Fin M → UnitAddCircle) → ℂ, Measurable T ∧ (∀ y, ‖T y‖ ≤ 1) ∧
      ∀ (z : Edge n → ℝ) (a : ℝ),
        (∀ Y, W (Y + readField z) = eTurn (a : UnitAddCircle) * W Y) →
        eTurn (a : UnitAddCircle) * maskMean M m W 0 0 = ((total n M)⁻¹ : ℝ) *
        ∫ y, T y * ∑ d ∈ Finset.univ.image fun l : Coins n M => divergence (current m l),
          part bitChar (fun l : Coins n M => divergence (current m l)) (line z m) d y *
            conj (part bitChar (fun l : Coins n M => divergence (current m l)) (line z m) d y) := by
  obtain ⟨T,hT,hT1,hmean⟩ := exists_test (M := M) m hW hW1
  refine ⟨T,hT,hT1,fun z a hflat => ?_⟩
  let D (l : Coins n M) := divergence (current m l)
  have hF := integral_char_mul_test (D := D) continuous_bitChar (ν := volume) hT hT1
    (line z m) 0
  simp only [add_zero] at hF
  rw [← hF, ← integral_const_mul, maskMean, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  have he : ∫ ξ : Edge n → ℝ, W (fun e => grad θ e + readField z e + (ξ e : UnitAddCircle))
      ∂(errorMeasure (reportError M) m) =
      ∫ y, T y * ((∏ e, ∏ j, (1 + (eTurn (y e j - seen (m e)
        (grad θ e + readField z e))).re) : ℝ) : ℂ) :=
    hmean (fun e => grad θ e + readField z e)
  have h1 (ξ : Edge n → ℝ) :
      W (fun e => grad θ e + readField z e + (ξ e : UnitAddCircle)) =
        eTurn (a : UnitAddCircle) * W (observation θ 0 ξ) := by
    rw [← hflat]
    congr 1
    funext e
    simp [observation, add_right_comm]
  simp_rw [h1] at he
  rw [integral_const_mul] at he
  simp only
  rw [mul_left_comm (eTurn _), he, mul_left_comm (((total n M)⁻¹ : ℝ) : ℂ),
    ← integral_const_mul (((total n M)⁻¹ : ℝ) : ℂ)]
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  rw [density]
  push_cast
  unfold D
  ring

end BoseGas2D.Gas.Phase
