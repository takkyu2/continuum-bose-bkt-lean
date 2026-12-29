module

public import Bulk.BayCost

/-! # A uniform bound for the first moment of a moving translate -/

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

structure Probe (v F : Space → ℝ≥0∞) : Prop where
  meas : Measurable F
  loc : ∃ b : Space, ∀ y, F y ≤ v (y-b)

lemma Probe.cap (hF : Probe v F) (hc : Cover v A) (p : Space) : F p ≤ ENNReal.ofReal A := by
  obtain ⟨b,hb⟩ := hF.loc
  exact (hb p).trans (hc.cap _)

lemma slice_cap (hv : IsRepulsive v) (hc : Cover v A) (hF : Probe v F)
    (hh : 0 < h) (i : Fin j) (p q : Space) :
    ENNReal.ofReal h * slice h p q i F ≤
      ENNReal.ofReal (charge h i * (4*A)) * walk (duration h j) p q := by
  obtain ⟨b,hb⟩ := hF.loc
  rw [slice_eq hh p q i hF.meas,mul_left_comm,mul_comm (walk _ _ _)]
  refine mul_le_mul_left ?_ (walk (duration h j) p q)
  have hd := spread_pos (start_pos hh i) (finish_pos hh i)
  let m := center (start h i) (finish h i) p q
  have hs := smooth hv hc hd m b
  refine (mul_le_mul_right ((lintegral_mono (μ:=volume) fun y =>
    mul_le_mul_right (hb y) (walk (spread (start h i) (finish h i)) m y)).trans hs)
    (ENNReal.ofReal h)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hh.le,charge]
  congr 1; ring

abbrev Tests (j : ℕ) := Fin j → Space → ℝ≥0∞

def bill (F : Tests j) (w : Fin (j+1) → Space) := ∑ i : Fin j, F i (w i.succ)

lemma bill_meas {F : Tests j} (hF : ∀ i, Measurable (F i)) : Measurable (bill F) :=
  Finset.measurable_sum _ fun i _ => (hF i).comp (measurable_pi_apply _)

lemma bill_eq {F : Tests j} (hF : ∀ i, Measurable (F i)) (h : ℝ) (p q : Space) :
    armIntegral h p q (bill F) = ∑ i : Fin j, slice h p q i (F i) :=
  arm_sum h p q univ (f:=fun i (w : Fin (j+1) → Space) => F i (w i.succ))
    (fun i => (hF i).comp (measurable_pi_apply _))

lemma bill_cap (hv : IsRepulsive v) (hc : Cover v A) {F : Tests j} (hF : ∀ i, Probe v (F i))
    (hh : 0 < h) (p q : Space) :
    ENNReal.ofReal h * armIntegral h p q (bill F) ≤
      ENNReal.ofReal (8*(4*A)) * walk (duration h j) p q := by
  have ha := hc.pos
  rw [bill_eq (fun i => (hF i).meas),mul_sum]
  refine (sum_le_sum (fun i _ => slice_cap hv hc (hF i) hh i p q)).trans ?_
  rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (charge_nonneg hh i) (by positivity)),← sum_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (charge_sum hh j) (by positivity))) _

end Bulk.Bay
