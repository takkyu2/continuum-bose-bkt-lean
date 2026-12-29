module

public import Bulk.LittoralCost

/-! # Cancellation of the marked interaction with its original Gibbs weight -/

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


def refund (F : Obs S) (g w : S → ℝ) (i : ℕ) (π : Perm ι) (X : ι → S) (Z : Fin (i+1) → S) :=
  fac (amt g Z + amt w Z) * F _ (sumCongr (finRotate (i+1)) π) (Sum.elim Z X)

def earned (G : Model S) (F : Obs S) (g w : S → ℝ) (i : ℕ) (π : Perm ι) (X : ι → S) :=
  ∫⁻ Z, loop G i Z * hit g Z * fac (-amt (w + field G X) Z) * refund F g w i π X Z
    ∂Measure.pi fun _ => G.μ

lemma cancel (G : Model S) (F : Obs S) (g w : S → ℝ) (r : ℕ)
    (hi : i < q) (π : Perm ι) (X : ι → S) (Z : Fin (i+1) → S) :
    let σ := sumCongr (finRotate (i+1)) π
    let Y := Sum.elim Z X
    dens G.M G.E σ Y * F _ σ Y * mark q g r σ (Sum.inl 0) Y =
      dens G.M G.E π X * (layer q g r π X *
        (loop G i Z * hit g Z * fac (-amt (w + field G X) Z) * refund F g w i π X Z)) := by
  dsimp only
  rw [mark_block,split,refund,← converted (g:=g) (q:=q) Z (by simpa using hi),loop,amt_add]
  have he : fac (-amt g Z) * fac (-(amt w Z + amt (field G X) Z)) * fac (amt g Z + amt w Z) =
      fac (-amt (field G X) Z) := by rw [fac_mul,fac_mul];congr 1;ring
  rw [← he]
  ring

lemma entry_eq (G : Model S) (hg : Measurable g) (hw : Measurable w) (hF : Legal F) (r : ℕ)
    (hi : i < q) (π : Perm ι) :
    entry G q g r F (Sum.inl 0) (sumCongr (finRotate (i+1)) π) =
    ∫⁻ X, dens G.M G.E π X * (layer q g r π X * earned G F g w i π X)
      ∂Measure.pi fun _ => G.μ := by
  let σ := sumCongr (finRotate (i+1)) π
  have hm := ((dens_meas G.links G.pair σ).mul (hF.meas σ)).mul
    (mark_meas hg q r σ (Sum.inl 0))
  erw [entry,lintegral_sum_type hm]
  refine lintegral_congr fun X => ?_
  have hf : Measurable fun Z : Fin (i+1) → S =>
      loop G i Z * hit g Z * fac (-amt (w + field G X) Z) * refund F g w i π X Z := by
    exact (((loop_meas G i).mul (hit_meas hg _)).mul
      (fac_meas.comp (amt_meas (hw.add (field_meas G X)) _).neg)).mul
      ((fac_meas.comp ((amt_meas hg _).add (amt_meas hw _))).mul
        ((hF.meas σ).comp (f:=fun Z => Sum.elim Z X) (Measurable.of_eval fun x => by
          cases x with
          | inl a => exact measurable_pi_apply a
          | inr b => exact measurable_const)))
  erw [earned,← lintegral_const_mul _ hf,← lintegral_const_mul _ (measurable_const.mul hf)]
  exact lintegral_congr (cancel G F g w r hi π X)

lemma cell_eq (G : Model S) (hg : Measurable g) (hw : Measurable w)
    (hF : Legal F) (r n : ℕ) (hi : i < q) :
    cellMass G q g r F n i =
      part G n (fun π X => layer q g r π X * earned G F g w i π X) := by
  unfold cellMass part
  simp_rw [entry_eq G hg hw hF r hi]

lemma earned_mono (G : Model S) (hg : Measurable g) (hw : Measurable w)
    (π : Perm ι) (X : ι → S) (i : ℕ) {a b : ℝ≥0∞}
    (ha : ∀ Z, a ≤ refund F g w i π X Z) (hb : ∀ Z, refund F g w i π X Z ≤ b) :
    cost G g (w + field G X) i * a ≤ earned G F g w i π X ∧
    earned G F g w i π X ≤ cost G g (w + field G X) i * b := by
  have hm := ((loop_meas G i).mul (hit_meas hg _)).mul
    (fac_meas.comp (amt_meas (hw.add (field_meas G X)) _).neg)
  unfold cost earned
  erw [← lintegral_mul_const _ hm,← lintegral_mul_const _ hm]
  exact ⟨lintegral_mono fun Z => mul_le_mul_right (ha Z) _,
    lintegral_mono fun Z => mul_le_mul_right (hb Z) _⟩

end Bulk.Littoral
