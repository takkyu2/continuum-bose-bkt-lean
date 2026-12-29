module

public import Bulk.LittoralRecover

/-! # Stability under the addition of one more short loop -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Littoral
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open BoseGas2D.Gas (orbit links pairSum)
open Shore (dens dens_meas)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {q k n m i j r l N : ℕ} {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {g : S → ℝ} {a b x y C : ℝ}
    {π : Perm ι} {σ : Perm κ} {X : ι → S} {Y : κ → S}

open Basin
open BoseGas2D.Gas (links_permCongr pairSum_comp lintegral_comp_relabel lintegral_sum_type)
variable {G : Model S} {F U : Obs S} {w f : S → ℝ}


omit [MeasurableSpace S] [DecidableEq ι] in
lemma hit_le (g : S → ℝ) (Z : ι → S) : hit g Z ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (by linarith [Real.exp_pos (-amt g Z)])

omit [MeasurableSpace S] [DecidableEq ι] in
lemma hit_self (hg : ∀ z, 0 ≤ g z) (Z : ι → S) :
    hit g Z + fac (-amt g Z) = 1 := by
  rw [hit,fac,← ENNReal.ofReal_add (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (amt_nn hg _)))) (Real.exp_pos _).le,sub_add_cancel,ENNReal.ofReal_one]

omit [MeasurableSpace S] [DecidableEq ι] in
lemma hit_add (hg : ∀ z, 0 ≤ g z) (hw : ∀ z, 0 ≤ w z) (Z : ι → S) :
    hit (g+w) Z ≤ hit g Z + hit w Z := by
  have h₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (amt_nn hg Z))
  have h₂ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (amt_nn hw Z))
  rw [hit,hit,hit,amt_add,neg_add,Real.exp_add,
    ← ENNReal.ofReal_add (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

omit [MeasurableSpace S] [DecidableEq ι] in
lemma hit_amt (g : S → ℝ) (Z : ι → S) : hit g Z ≤ ENNReal.ofReal (amt g Z) :=
  ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-amt g Z)])

lemma price_mono (G : Model S) (g : S → ℝ) (q : ℕ) (h : ∀ z, w z ≤ f z) :
    price G q g f ≤ price G q g w := by
  refine sum_le_sum fun i _ => lintegral_mono fun Z => mul_le_mul_right ?_ _
  exact fac_le.mpr (neg_le_neg (sum_le_sum fun _ _ => h _))

lemma price_le (G : Model S) (g : S → ℝ) (q : ℕ) (hw : ∀ z, 0 ≤ w z) :
    price G q g w ≤ price G q g 0 := price_mono _ _ _ hw

lemma decline (G : Model S) (g : S → ℝ) (q : ℕ)
    (hf' : Measurable f) (hw : ∀ z, 0 ≤ w z) (hf : ∀ z, 0 ≤ f z) :
    price G q g w ≤ price G q g (w+f) + price G q f 0 := by
  unfold price
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hm : Measurable fun Z => loop G i Z * hit f Z * fac (-amt 0 Z) :=
    (((loop_meas G i).mul (hit_meas hf' _)).mul
      (fac_meas.comp (amt_meas (g:=0) measurable_const _).neg))
  unfold cost
  rw [← lintegral_add_right _ hm]
  refine lintegral_mono fun Z => ?_
  have h₁ : fac (-amt w Z) ≤ 1 := by
    rw [← fac_zero,fac_le]
    exact neg_nonpos.mpr (amt_nn hw _)
  have h₂ : loop G i Z * hit g Z * fac (-amt w Z) ≤ loop G i Z :=
    (mul_le_of_le_one_right' h₁).trans (mul_le_of_le_one_right' (hit_le _ _))
  have he := congrArg (fun t => loop G i Z * hit g Z * fac (-amt w Z) * t) (hit_self hf Z)
  rw [mul_one,mul_add] at he
  refine he.symm.le.trans ?_
  rw [amt_add,neg_add,← fac_mul,show amt (0:S → ℝ) Z = 0 by simp [amt],neg_zero,fac_zero,mul_one,add_comm (_ * hit f Z) (_ * fac (-amt f Z))]
  exact add_le_add (le_of_eq (mul_assoc ..)) (mul_le_mul_left h₂ _)

omit [DecidableEq ι] [DecidableEq κ] in
lemma field_map (G : Model S) (e : ι ≃ κ) (Y : κ → S) :
    field G Y = field G (Y ∘ e) := by
  funext z
  exact (Equiv.sum_comp e (fun j => G.E z (Y j))).symm

omit [DecidableEq ι] [DecidableEq κ] in
lemma field_join (G : Model S) (Z : ι → S) (Y : κ → S) :
    field G (Sum.elim Z Y) = field G Z + field G Y := by
  funext z
  simp [field,Fintype.sum_sum_type]

lemma price_meas (G : Model S) (q : ℕ) (hg : Measurable g) (hw : Measurable w) (ι : Type)
    [Fintype ι] : Measurable (fun X : ι → S => price G q g (w + field G X)) := by
  let e := (Fintype.equivFin ι).symm
  have hm : Measurable fun X : ι → S => X ∘ e :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  have he (X : ι → S) : field G X = field G (X ∘ e) := field_map G e X
  simp_rw [he]
  exact measurable_fun_sum _ fun i _ => (cost_meas G hg hw _ i).comp hm

end Bulk.Littoral
