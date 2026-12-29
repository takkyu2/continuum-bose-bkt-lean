module

public import Bulk.LittoralTotal

/-! # The free cost and the cost in a fixed environment -/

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


def amt (g : S → ℝ) (X : ι → S) := ∑ i, g (X i)
def field (G : Model S) (X : ι → S) (z : S) := ∑ i, G.E z (X i)
def hit (g : S → ℝ) (Z : ι → S) := ENNReal.ofReal (1-Real.exp (-amt g Z))

def loop (G : Model S) (i : ℕ) (Z : Fin (i+1) → S) :=
  ((i+1:ℕ):ℝ≥0∞)⁻¹ * dens G.M G.E (finRotate (i+1)) Z

def cost (G : Model S) (g w : S → ℝ) (i : ℕ) :=
  ∫⁻ Z, loop G i Z * hit g Z * fac (-amt w Z) ∂Measure.pi fun _ => G.μ

def price (G : Model S) (q : ℕ) (g w : S → ℝ) :=
  ∑ i ∈ range q, cost G g w i

omit [MeasurableSpace S] [DecidableEq ι] in
lemma amt_add (g w : S → ℝ) (Z : ι → S) :
    amt (g+w) Z = amt g Z + amt w Z := by
  simp only [amt,Pi.add_apply,sum_add_distrib]

omit [MeasurableSpace S] [DecidableEq ι] in
lemma amt_nn (hg : ∀ z, 0 ≤ g z) (Z : ι → S) : 0 ≤ amt g Z :=
  sum_nonneg fun _ _ => hg _

omit [DecidableEq ι] in
lemma field_nn (G : Model S) (X : ι → S) (z : S) : 0 ≤ field G X z :=
  sum_nonneg fun _ _ => G.pos _ _

omit [DecidableEq ι] in
lemma field_meas (G : Model S) (X : ι → S) : Measurable (field G X) :=
  measurable_fun_sum _ fun i _ => G.pair.comp (f:=fun z => (z,X i))
    (measurable_id.prodMk measurable_const)

lemma amt_meas (hg : Measurable g) (ι : Type) [Fintype ι] :
    Measurable (amt g (ι:=ι)) :=
  measurable_fun_sum _ fun i _ => hg.comp (measurable_pi_apply i)

lemma hit_meas (hg : Measurable g) (ι : Type) [Fintype ι] :
    Measurable (hit g (ι:=ι)) :=
  (measurable_const.sub (amt_meas hg ι).neg.exp).ennreal_ofReal

lemma loop_meas (G : Model S) (i : ℕ) : Measurable (loop G i) :=
  measurable_const.mul (dens_meas G.links G.pair _)

lemma fac_meas : Measurable fac := measurable_id.exp.ennreal_ofReal

lemma cost_meas (G : Model S) (hg : Measurable g) (hw : Measurable w) (n i : ℕ) :
    Measurable (fun X : Fin n → S => cost G g (w + field G X) i) := by
  have h : Measurable fun p : (Fin n → S) × (Fin (i+1) → S) =>
      amt (w + field G p.1) p.2 :=
    measurable_fun_sum _ fun j _ =>
      (hw.comp ((measurable_pi_apply j).comp measurable_snd)).add
        (measurable_fun_sum _ fun l _ => G.pair.comp
          (f:=fun p : (Fin n → S) × (Fin (i+1) → S) => (p.2 j,p.1 l)) (by fun_prop))
  exact ((((loop_meas G i).mul (hit_meas hg _)).comp measurable_snd).mul
    (fac_meas.comp h.neg)).lintegral_prod_right'

omit [MeasurableSpace S] [DecidableEq ι] in
lemma converted (Z : ι → S) (hq : Fintype.card ι ≤ q) :
    fac (-amt g Z) * bonus q g Z univ = hit g Z := by
  rw [bonus,ite_eq_left ((card_univ).le.trans hq),fac,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,hit]
  change ENNReal.ofReal (Real.exp (-amt g Z) * (Real.exp (amt g Z)-1)) = _
  rw [mul_sub,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

lemma split (G : Model S) (π : Perm ι) (σ : Perm κ) (Z : ι → S) (X : κ → S) :
    dens G.M G.E (sumCongr π σ) (Sum.elim Z X) =
      dens G.M G.E σ X * (dens G.M G.E π Z * fac (-amt (field G X) Z)) := by
  simp only [dens,fac,amt,field,BoseGas2D.Gas.links_sumCongr,
    BoseGas2D.Gas.pairSum_sum_elim G.symm,neg_add,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_mul (mul_pos (Real.exp_pos _)
      (Real.exp_pos _)).le]
  ring

end Bulk.Littoral
