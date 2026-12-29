module

public import Bulk.StraitSort

/-! # Holding the entire marked cycle fixed -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Strait
open Littoral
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
variable {G : Model S}  {w f : S → ℝ}
variable {δ ε H B : ℝ} {p : ℕ}

variable {F U : Root S} {A : ℕ} {D : Fin (i+1) → S}

def view (G : Model S) (F : Root S) (A : ℕ) (D : Fin (i+1) → S) : Obs S :=
  fun ι _ _ π X => if A ≤ i+1+Fintype.card ι then
    fac (-amt (field G D) X) * F _ (sumCongr (finRotate (i+1)) π) (Sum.inl 0) (Sum.elim D X)
    else 0

omit [DecidableEq ι] [DecidableEq κ] in
lemma across (G : Model S) (X : ι → S) (Y : κ → S) :
    amt (field G X) Y = amt (field G Y) X := by
  unfold amt field
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => G.symm ..

def raw (G : Model S) (F : Root S) (i : ℕ) (π : Perm ι)
    (D : Fin (i+1) → S) (X : ι → S) :=
  let σ := sumCongr (finRotate (i+1)) π
  dens G.M G.E σ (Sum.elim D X) * F _ σ (Sum.inl 0) (Sum.elim D X)

lemma raw_meas (G : Model S) (hF : Lawful F) (i : ℕ) (π : Perm ι) :
    Measurable (Function.uncurry (raw G F i π)) := by
  let σ := sumCongr (finRotate (i+1)) π
  exact ((dens_meas G.links G.pair σ).mul (hF.meas σ (Sum.inl 0))).comp
    (f:=fun p : (Fin (i+1) → S) × (ι → S) => Sum.elim p.1 p.2) (Measurable.of_eval fun x => by
      cases x with
      | inl a => exact (measurable_pi_apply a).comp measurable_fst
      | inr b => exact (measurable_pi_apply b).comp measurable_snd)

lemma line_swap (G : Model S) (hF : Lawful F) (i : ℕ) (π : Perm ι) :
    line G F (Sum.inl 0) (sumCongr (finRotate (i+1)) π) =
    ∫⁻ D, ∫⁻ X, raw G F i π D X ∂Measure.pi fun _ => G.μ ∂Measure.pi fun _ => G.μ := by
  let σ := sumCongr (finRotate (i+1)) π
  erw [line,lintegral_sum_type ((dens_meas G.links G.pair σ).mul (hF.meas σ (Sum.inl 0)))]
  exact (lintegral_lintegral_swap (raw_meas G hF i π).aemeasurable).symm

def slab (G : Model S) (F : Root S) (i n : ℕ) (D : Fin (i+1) → S) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), ∫⁻ X, raw G F i π D X ∂Measure.pi fun _ => G.μ

lemma slab_meas (G : Model S) (hF : Lawful F) (i n : ℕ) : Measurable (slab G F i n) :=
  measurable_const.mul (measurable_fun_sum _ fun π _ => (raw_meas G hF i π).lintegral_prod_right')

lemma page_eq (G : Model S) (hF : Lawful F) (n i : ℕ) :
    page G F n i = ∫⁻ D, slab G F i n D ∂Measure.pi fun _ => G.μ := by
  unfold page slab
  simp_rw [line_swap G hF]
  have hm (π : Perm (Fin n)) (_ : π ∈ univ) :=
    (raw_meas G hF i π).lintegral_prod_right' (ν:=Measure.pi fun _ => G.μ)
  erw [← lintegral_finsetSum _ hm,← lintegral_const_mul _ (measurable_fun_sum _ hm)]
  rfl

lemma slab_eq (G : Model S) (hF : Lawful F) (A n : ℕ) (D : Fin (i+1) → S) :
    (if A ≤ i+1+n then slab G F i n D else 0) =
    dens G.M G.E (finRotate (i+1)) D * part G n (view G F A D _) := by
  by_cases h : A ≤ i+1+n
  · rw [ite_eq_left h,slab,part,mul_left_comm (dens ..),mul_sum univ _ (dens ..)]
    refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
    let σ := sumCongr (finRotate (i+1)) π
    have hm : Measurable fun X => view G F A D _ π X := by
      simp only [view,Fintype.card_fin,h,↓reduceIte]
      refine (fac_meas.comp (amt_meas (field_meas G D) _).neg).mul
        ((hF.meas σ (Sum.inl 0)).comp (f:=fun X : Fin n → S => Sum.elim D X) ?_)
      exact Measurable.of_eval fun z => by cases z <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
        first | exact measurable_const | exact measurable_pi_apply _
    erw [← lintegral_const_mul _ ((dens_meas G.links G.pair π).mul hm)]
    refine lintegral_congr fun X => ?_
    simp only [raw,view,Pi.mul_apply,Fintype.card_fin,h,↓reduceIte,Littoral.split,across G X D]
    ring
  simp [part,view,h]

end Bulk.Strait
