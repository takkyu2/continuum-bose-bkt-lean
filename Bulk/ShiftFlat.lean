module

public import Bulk.ShiftDamage

/-! # A flat test forces pairs with exactly the desired displacement -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate
open BoseGas2D.Gas.Phase

open BoseGas2D.Gas (Plane)
open Planar Currents
variable {n M : ℕ} [NeZero n]

def Hits (M : ℕ) (z : Plane) (m : Mask n) :=
  ∀ A : Finset (Coins n M), Fintype.card (Coins n M) ≤ A.card + Fintype.card (Coins n M)/64 →
    ¬Missing (fun l => divergence (current m l)) (fun l => flux z (current m l)) (z 0) A

lemma zoom (z : Plane) (m : Mask n) (t : ℝ) (l : Coins n M) :
    line (step (t • z)) m l = wave (flux z (current m l)*t) := by
  unfold line lineSum flux
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rcases e with ⟨_,_|_⟩ <;>simp [step] <;>ring

lemma test [NeZero M] (m : Mask n) {z : Plane} (hbad : ¬ Hits M z m)
    {W : (Edge n → UnitAddCircle) → ℂ} (hW : Measurable W)
    (hW1 : ∀ Y, ‖W Y‖ ≤ 1)
    (hflat : ∀ (Y Z : Edge n → UnitAddCircle), curl Z = 0 →
      W (Y + Z) = eTurn (∑ e, circuit n e • Z e) * W Y) :
    ‖maskMean M m W 0 0‖ ≤ 1/4 := by
  obtain ⟨T,hT,hT1,h⟩ := formula (M:=M) m hW hW1
  unfold Hits at hbad
  push Not at hbad
  obtain ⟨A,hA,ha⟩ := hbad
  have htot : 0 < total n M := total_pos
  have hle : ‖(total n M : ℂ)*maskMean M m W 0 0‖ ≤ Fintype.card (Coins n M)/(4:ℝ) := by
    refine ha.bound continuous_bitChar integral_bitChar_mul_conj hT hT1 hA ?_
    intro t
    have ht := h (step (t • z)) ((t • z) 0) (fun Y => by
      rw [← around (n:=n)]
      exact hflat Y (field n (t • z)) (roll _))
    have he : wave (z 0*t) * eTurn (((t • z) 0 : ℝ) : UnitAddCircle) = 1 := by
      rw [wave,← eTurn_add]
      simp [mul_comm,TurnExp.eTurn_zero]
    rw [show line (M:=M) (step (t • z)) m = (fun l => wave (flux z (current m l)*t)) from
      funext (zoom z m t)] at ht
    unfold readout sector
    have hh := congrArg (fun x => (total n M : ℂ)*(wave (z 0*t)*x)) ht
    dsimp only at hh
    rw [← mul_assoc (wave _),he,one_mul] at hh
    rw [hh,Complex.ofReal_inv]
    have hn : (total n M : ℂ) ≠ 0 := by exact_mod_cast htot.ne'
    field_simp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos htot] at hle
  exact le_of_mul_le_mul_left (by change _ ≤ total n M * _;rw [← mul_div_assoc,mul_one];exact hle) htot

end Bulk.RelayShift
