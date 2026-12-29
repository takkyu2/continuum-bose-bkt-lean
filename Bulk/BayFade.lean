module

public import Bulk.BayTail

/-! # Turning the free bridge first moment into a deficit without linearization -/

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

lemma fade_step (hv : IsRepulsive v) (hc : Cover v A) (hh : 0 < h) (hh' : h ≤ 1)
    {G : Tests (j+1)} (hG : ∀ i, Probe v (G i)) (p q y : Space)
    (ih : armIntegral h y q (fade h (shiftTest G)) +
      ENNReal.ofReal (unitCost (4*A)) * (ENNReal.ofReal h * armIntegral h y q (bill (shiftTest G))) ≤
        walk (duration h j) y q) :
    armIntegral h y q (fun w : Fin (j+1) → Space => fade h G (Fin.cons p w)) +
      ENNReal.ofReal (unitCost (4*A)) * (ENNReal.ofReal h *
        armIntegral h y q (fun w : Fin (j+1) → Space => bill G (Fin.cons p w))) ≤
      walk (duration h j) y q := by
  have ha := hc.pos
  have hf := (hG 0).cap hc y
  have ht := ne_of_lt (lt_of_le_of_lt hf ENNReal.ofReal_lt_top)
  have hw : (G 0 y).toReal ≤ A := (ENNReal.toReal_le_toReal ht
    ENNReal.ofReal_ne_top).mpr hf |>.trans_eq (ENNReal.toReal_ofReal ha.le)
  have h₀ := ENNReal.toReal_nonneg (a:=G 0 y)
  have h₁ : h * (G 0 y).toReal ≤ 4*A := by nlinarith
  rw [fade_cons h (fun i => (hG i).meas),bill_cons hh (fun i => (hG i).meas),mul_add,
    ← mul_assoc (ENNReal.ofReal h),neg_mul]
  have he := absorb (by positivity) h₁ le_rfl (mul_nonneg hh.le h₀)
    (bill_cap hv hc (F:=shiftTest G) (fun i => hG i.succ) hh y q) ih
  rwa [ENNReal.ofReal_mul hh.le,ENNReal.ofReal_toReal ht] at he

theorem fade_bound (hv : IsRepulsive v) (hc : Cover v A) (hh : 0 < h) (hh' : h ≤ 1)
    {G : Tests j} (hG : ∀ i, Probe v (G i)) (p q : Space) :
    armIntegral h p q (fade h G) + ENNReal.ofReal (unitCost (4*A)) *
      (ENNReal.ofReal h * armIntegral h p q (bill G)) ≤ walk (duration h j) p q := by
  induction j generalizing p with
  | zero =>
    rw [arm_zero h p q (fade_meas _ fun i => (hG i).meas),
      arm_zero h p q (bill_meas fun i => (hG i).meas)]
    simp [fade,bill,duration,walk]
  | succ j ih =>
    have hf := fade_meas h (fun i => (hG i).meas)
    have hg := bill_meas (fun i => (hG i).meas)
    have he : duration h (j+1) = h + duration h j := by unfold duration; push_cast; ring
    have hm : Measurable fun y => ENNReal.ofReal (Bulk.heat h (y-p)) *
        armIntegral h y q (fun w : Fin (j+1) → Space => fade h G (Fin.cons p w)) :=
      Measurable.mul (by fun_prop) (measurable_arm h q (hf.comp (measurable_consPoint p _)))
    rw [he,← walk_join hh (by unfold duration; positivity),arm_succ h p q hf,arm_succ h p q hg,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left hm]
    refine lintegral_mono fun y => ?_
    rw [mul_left_comm (ENNReal.ofReal h),mul_left_comm (ENNReal.ofReal (unitCost _)),
      ← mul_add]
    exact mul_le_mul_right (fade_step hv hc hh hh' hG p q y
      (ih (G:=shiftTest G) (fun i => hG i.succ) y)) _

end Bulk.Bay
