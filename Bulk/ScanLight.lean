module

public import Bulk.ScanTotal
public import Bulk.ScanMass

/-! # Removing ordered charge tests by the local integral bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

variable {P u g : ℝ} {U : Finset (Box k)} {f : Fee L r}

lemma expense_covered (f : Fee L r) (U : Finset (Box k)) (A : ℝ) (W : Fin n → Arm r) (i : Fin n)
    (hL : 0 < L) (hs : 1 ≤ L/k)
    (b a : Space) (ha : a ∈ ball b 1) (z : Space) :
    ENNReal.ofReal (Real.exp (alert f U A i W a z) - 1) ≤
      ENNReal.ofReal (Real.exp 1) *
      ∑ x ∈ boxNear 2 {boxOf L k b},
        ∑ l ∈ (if ((observers L x W (Finset.Iio i)).card:ℝ) ≤ A then
          observers L x W (Finset.Iio i) else ∅), f.cost (W l) a z := by
  unfold alert
  split_ifs with h
  · obtain ⟨x,_,hc,_,ho,hf⟩ := h
    have h₁ : boxOf L k a ∈ boxNear 1 {boxOf L k b} :=
      boxOf_mem_of_norm_le hL (by
        simpa only [Nat.cast_one,one_mul] using
          (show ‖a-b‖ < 1 by rwa [← dist_eq_norm]).le.trans hs)
    have hx := mem_boxNear_trans (mem_boxNear_symm hc) h₁
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one)).trans
      (le_mul_of_one_le_right zero_le ?_)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hx)
    rwa [ite_eq_left ho]
  simp

lemma alert_light (f : Fee L r) (U : Finset (Box k)) (A : ℝ) (W : Fin n → Arm r) (i : Fin n)
    (hL : 0 < L) (hs : 1 ≤ L/k) (hu : 0 < u) (ha : 0 ≤ A) (he : 0 ≤ ε)
    (hcost : Real.exp 1 * (125 * (A * ε)) ≤ budget u P g)
    (hf : f.Small δ ε) :
    Light L δ u P g (boxNear 1 U) (fun a z => ENNReal.ofReal (Real.exp (alert f U A i W a z) - 1)) := by
  constructor
  · have hm : Measurable fun p : Space × Space => alert f U A i W p.1 p.2 :=
      meas_alert f U A i measurable_const measurable_fst measurable_snd
    exact ((Real.measurable_exp.comp hm).sub_const 1).ennreal_ofReal
  · intro a z hz
    unfold alert at hz
    split_ifs at hz with h
    · obtain ⟨x,hx,hb,he,_⟩ := h
      exact ⟨mem_boxNear.mpr ⟨x,hx,by simpa using mem_boxNear.mp hb⟩,he⟩
    simp at hz
  intro b
  let I := fun x : Box k => if ((observers L x W (Finset.Iio i)).card:ℝ) ≤ A then
      observers L x W (Finset.Iio i) else ∅
  let G (x : Box k) (a z : Space) := ∑ l ∈ I x, f.cost (W l) a z
  let V := boxNear 2 {boxOf L k b}
  have hm (x : Box k) : M2 (G x) := M2.sum (G:=fun l => f.cost (W l)) (fun l => f.row (W l))
  have h₁ (x : Box k) : mass δ b (G x) ≤ ENNReal.ofReal (A * ε) := by
    have hj : ((I x).card : ℝ) ≤ A := by
      dsimp [I]
      split_ifs <;> simp_all only [Finset.card_empty,Nat.cast_zero]
    have h₂ := mass_sum δ b (I x) (fun l => f.cost (W l)) (fun l => f.row (W l))
    refine h₂.le.trans ((Finset.sum_le_sum (fun l _ => hf (W l) b)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul ha]
    exact mul_le_mul_left (by simpa using
      ENNReal.ofReal_le_ofReal hj) _
  refine (mass_bound (δ:=δ) (b:=b) ENNReal.ofReal_ne_top
      (G:=fun a z => ∑ x ∈ V, G x a z) (expense_covered f U A W i hL hs b)).trans ?_
  rw [mass_sum δ b V G hm]
  refine (mul_le_mul_right (Finset.sum_le_sum (fun x _ => h₁ x)) _).trans
    (le_trans ?_ (ENNReal.ofReal_le_ofReal hcost))
  rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 125)]
  have h₃ : (V.card:ℝ) ≤ 125 := by
    refine (number _ _).trans ?_
    norm_num
  exact mul_le_mul_right (mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal h₃) _) _

end Bulk.Scan
