module

public import Bulk.BayChoice

/-! # Deficit for an interacting bridge in an arbitrary environment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}

def credit (v : Space → ℝ≥0∞) (A R t h : ℝ) :=
  ENNReal.ofReal (unitCost (4*A)) * ENNReal.ofReal h * yieldRate v R t

def risk (v : Space → ℝ≥0∞) (A R t h : ℝ) (n : ℕ) :=
  1 + credit v A R t h * n * ENNReal.ofReal (1/8)

lemma charge_gain {D P B R E F η : ℝ≥0∞} (m : ℕ) (h₁ : D + B * (E * F) ≤ P)
    (h₂ : η * R ≤ F + m * (η * ENNReal.ofReal (1/8) * P)) :
    D + R * (B*E*η) ≤ (1 + B*E*η*m*ENNReal.ofReal (1/8))*P := by
  calc
    _ = D + B*E*(η*R) := by ring
    _ ≤ D + B*E*(F + m * (η * ENNReal.ofReal (1/8) * P)) := by gcongr
    _ = (D+B*(E*F)) + B*E*η*m*ENNReal.ofReal (1/8)*P := by ring
    _ ≤ P + B*E*η*m*ENNReal.ofReal (1/8)*P := by gcongr
    _ = _ := by ring

theorem bridge_gain (hv : IsRepulsive v) (hc : Cover v A) (hr : ∀ x, R < ‖x‖ → v x = 0)
    (hh : 0 < h) (hh' : h ≤ 1) (ht : 1 ≤ duration h j) (hi : Interior h I)
    (hH : ∀ i, Access v (duration h j) (U i) (H i)) (p q : Space)
    {f : (Fin (j+1) → Space) → ℝ≥0∞}
    (hf : ∀ w, f w ≤ ENNReal.ofReal (Real.exp (-h * ∑ i : Fin j, U i (w i.succ)))) :
    armIntegral h p q (fun w => f w * (1 + gate I H w * credit v A R (duration h j) h)) ≤
      risk v A R (duration h j) h I.card * walk (duration h j) p q := by
  obtain ⟨G,hG,hU,hs⟩ := select hv hr hh ht hi hH p q
  let r := credit v A R (duration h j) h
  have hm := gate_meas I (fun i => (hH i).meas)
  refine le_trans (b:=armIntegral h p q (fun w => fade h G w + gate I H w * r)) ?_ ?_
  · refine lintegral_mono fun w => mul_le_mul_right ?_ _
    change f w * (1+gate I H w*r) ≤ fade h G w + gate I H w*r
    rw [mul_add,mul_one]
    refine add_le_add ((hf w).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sum_le_sum fun i _ => hU i (w i.succ)) (by linarith))))) ?_
    have hb : f w ≤ 1 := (hf w).trans (ENNReal.ofReal_le_one.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (sum_nonneg fun i _ => (hH i).pos _))))
    exact (mul_le_mul_left hb _).trans_eq (one_mul _)
  rw [arm_add h p q (fade_meas h (fun i => (hG i).meas)) (hm.mul_const r),
    arm_mul_const h p q hm r]
  exact charge_gain I.card (fade_bound hv hc hh hh' hG p q) hs

end Bulk.Bay
