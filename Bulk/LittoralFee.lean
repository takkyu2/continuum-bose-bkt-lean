module

public import Bulk.LittoralCascade

/-! # The short-loop error is an intersection of two encounters -/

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
variable {δ ε H B : ℝ} {p : ℕ}


def disturbance (G : Model S) (q : ℕ) (g w : S → ℝ) :=
  ∑ i ∈ range q, ∫⁻ Z, loop G i Z * hit g Z * hit w Z ∂Measure.pi fun _ => G.μ

lemma disturbance_add (G : Model S) (q : ℕ) (g : S → ℝ) (hw : Measurable w)
    (hg : Measurable g) (hw' : ∀ z, 0 ≤ w z) :
    disturbance G q g w + price G q g w = price G q g 0 := by
  unfold disturbance price cost
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  erw [← lintegral_add_left (((loop_meas G i).mul (hit_meas hg _)).mul (hit_meas hw _))]
  refine lintegral_congr fun Z => ?_
  simp only [Pi.mul_apply,← mul_add,hit_self hw',show amt (0:S → ℝ) Z = 0 by simp [amt],
    neg_zero,fac_zero]

lemma disturbance_meas (G : Model S) (q : ℕ) (hg : Measurable g) (hw : Measurable w)
    (ι : Type) [Fintype ι] :
    Measurable (fun X : ι → S => disturbance G q g (w + field G X)) := by
  refine measurable_fun_sum _ fun i _ => ?_
  have hm : Measurable fun p : (ι → S) × (Fin (i+1) → S) => amt (w + field G p.1) p.2 :=
    measurable_fun_sum _ fun j _ =>
      (hw.comp ((measurable_pi_apply j).comp measurable_snd)).add
        (measurable_fun_sum _ fun l _ => G.pair.comp
          (f:=fun p : (ι → S) × (Fin (i+1) → S) => (p.2 j,p.1 l)) (by fun_prop))
  exact ((((loop_meas G i).mul (hit_meas hg _)).comp measurable_snd).mul
    (measurable_const.sub hm.neg.exp).ennreal_ofReal).lintegral_prod_right'

def fee (G : Model S) (q : ℕ) (g : S → ℝ) := (price G q g 0).toReal

omit [DecidableEq ι] in
lemma Control.bill (h : Control G q g w δ) (X : ι → S) :
    (disturbance G q g (w + field G X)).toReal + localCost G q g w X = fee G q g := by
  have he := disturbance_add G q g (h.mw.add (field_meas G X)) h.mg
    (fun z => add_nonneg (h.pw z) (field_nn G X z))
  have h₁ := ENNReal.add_ne_top.mp (show disturbance G q g (w + field G X) + price G q g (w + field G X) ≠ ∞ by rw [he];exact h.fin)
  exact (ENNReal.toReal_add h₁.1 h₁.2).symm.trans (congrArg ENNReal.toReal he)

omit [DecidableEq ι] in
lemma Control.save (h : Control G q g w δ) (hd : p*δ ≤ 1)
    (hc : fee G q g ≤ C)
    (hp : ∀ x : ℝ, 0 ≤ x → x ≤ C → fac x ≤ 2 * ∑ r ∈ range p, term x r) (X : ι → S) :
    1 ≤ disturbance G q g (w + field G X) +
      (2*fac (1-fee G q g)) * ∑ r ∈ range p, term (credit G q g w δ p X) r := by
  let D := disturbance G q g (w + field G X)
  let c := credit G q g w δ p X
  have he : D.toReal + localCost G q g w X = fee G q g := h.bill X
  have hx : c ≤ C := by
    refine max_le ((show 0 ≤ fee G q g from ENNReal.toReal_nonneg).trans hc) ?_
    linarith [ENNReal.toReal_nonneg (a:=D),mul_nonneg (Nat.cast_nonneg p (α:=ℝ)) h.pos]
  have hy : localCost G q g w X - p*δ ≤ c := le_max_right _ _
  have hl : -D.toReal ≤ 1-fee G q g+c := by linarith
  have ha : (1:ℝ≥0∞) ≤ D + fac (-D.toReal) := by
    rw [fac]
    refine le_trans ?_ (add_le_add ENNReal.ofReal_toReal_le le_rfl)
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.exp_pos _).le,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-D.toReal)])
  refine ha.trans (add_le_add le_rfl ((fac_le.mpr hl).trans ?_))
  rw [← fac_mul]
  exact (mul_le_mul_right (hp _ (le_max_left _ _) hx) _).trans_eq (by unfold credit;ring)

end Bulk.Littoral
