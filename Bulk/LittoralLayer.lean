module

public import Bulk.LittoralCycles
public import Bulk.BasinPrice

/-! # Recovering all short-cycle interactions from elementary symmetric sums -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Littoral
open MeasureTheory Finset
open scoped ENNReal Nat
open BoseGas2D.Gas (orbit links pairSum)
open Shore (dens dens_meas)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {q k n m i j r l N : ℕ} {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {g : S → ℝ} {a b x y C : ℝ}
    {π : Perm ι} {σ : Perm κ} {X : ι → S} {Y : κ → S}

open Basin
open BoseGas2D.Gas.Tag (relabel card_block block)

def bonus (q : ℕ) (g : S → ℝ) (X : ι → S) (C : Finset ι) : ℝ≥0∞ :=
  if C.card ≤ q then ENNReal.ofReal (Real.exp (∑ i ∈ C, g (X i))-1) else 0

def layer (q : ℕ) (g : S → ℝ) (r : ℕ) (π : Perm ι) (X : ι → S) :=
  coeff (cycles π) (bonus q g X) r

def mark (q : ℕ) (g : S → ℝ) (r : ℕ) (π : Perm ι) (i : ι) (X : ι → S) :=
  ((orbit π i).card:ℝ≥0∞)⁻¹ * (bonus q g X (orbit π i) *
    coeff ((cycles π).erase (orbit π i)) (bonus q g X) r)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [MeasurableSpace S] in
lemma bonus_map (e : ι ↪ κ) (Y : κ → S) (C : Finset ι) :
    bonus q g Y (C.map e) = bonus q g (Y ∘ e) C := by
  simp only [bonus,card_map,sum_map,Function.comp_apply]

omit [MeasurableSpace S] in
lemma mark_map (e : ι ≃ κ) (π : Perm ι) (i : ι) (Y : κ → S) :
    mark q g r (e.permCongr π) (e i) Y = mark q g r π i (Y ∘ e) := by
  rw [mark,mark,relabel,card_map,bonus_map,cycles_map]
  let c := (mapEmbedding e.toEmbedding).toEmbedding
  rw [show (orbit π i).map e.toEmbedding = c (orbit π i) from rfl,← map_erase,coeff_map]
  have he : (fun a => bonus q g Y (c a)) = bonus q g (Y ∘ e) := funext (bonus_map _ _)
  rw [he]
  rfl

omit [MeasurableSpace S] in
lemma mark_block [NeZero k] (π : Perm ι) (Z : Fin k → S) (X : ι → S) :
    mark q g r (sumCongr (finRotate k) π) (Sum.inl 0) (Sum.elim Z X) =
      (k:ℝ≥0∞)⁻¹ * (bonus q g Z univ * layer q g r π X) := by
  rw [mark,card_block,cycles_strip,block,bonus_map,coeff_map]
  have he : (fun a : Finset ι =>
      bonus q g (Sum.elim Z X) ((mapEmbedding Function.Embedding.inr).toEmbedding a)) =
      bonus q g X := funext (bonus_map Function.Embedding.inr _)
  rw [he]
  rfl

omit [MeasurableSpace S] in
lemma layer_step (q : ℕ) (g : S → ℝ) (r : ℕ) (π : Perm ι) (X : ι → S) :
    ((r+1:ℕ):ℝ≥0∞) * layer q g (r+1) π X = ∑ i, mark q g r π i X := by
  rw [layer,coeff_step,cycles_sum]; rfl

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace S] in
lemma bonus_one (hg : ∀ y, 0 ≤ g y) (q : ℕ) (X : ι → S) (C : Finset ι) :
    1 + bonus q g X C = fac (∑ i ∈ C, if C.card ≤ q then g (X i) else 0) := by
  by_cases h : C.card ≤ q
  · simp only [bonus,h,↓reduceIte,fac]
    have he := Real.one_le_exp (x:=∑ i ∈ C, g (X i)) (sum_nonneg fun i _ => hg _)
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr he),
      show (1:ℝ) + (Real.exp (∑ i ∈ C, g (X i))-1) = _ from add_sub_cancel _ _]
  simp [h,bonus]

omit [MeasurableSpace S] in
lemma layer_sum (hg : ∀ y, 0 ≤ g y) (hN : Fintype.card ι ≤ N) (q : ℕ) (π : Perm ι)
    (X : ι → S) :
    (∑ r ∈ range (N+1), layer q g r π X) = fac (Shore.total q g π X) := by
  unfold layer
  rw [coeff_sum _ _ ((cycles_card π).trans hN)]
  simp_rw [bonus_one hg]
  unfold Shore.total Shore.score
  rw [cycles_group π (fun C i => if C.card ≤ q then g (X i) else 0)]
  generalize cycles π = A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert c A hc ih => rw [prod_insert hc,sum_insert hc,ih,fac_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma bonus_meas (hg : Measurable g) (q : ℕ) (C : Finset ι) :
    Measurable (fun X : ι → S => bonus q g X C) := by
  by_cases h : C.card ≤ q
  · simp only [bonus,h,↓reduceIte]
    exact (((measurable_fun_sum _ (fun i _ => hg.comp (measurable_pi_apply i))).exp).sub
      measurable_const).ennreal_ofReal
  simp only [bonus,h,↓reduceIte]
  exact measurable_const

omit [Fintype ι] [DecidableEq ι] in
lemma coeff_meas (hg : Measurable g) (q r : ℕ) (A : Finset (Finset ι)) :
    Measurable (fun X : ι → S => coeff A (bonus q g X) r) :=
  measurable_fun_sum _ (fun _ _ => measurable_fun_prod _ (fun C _ => bonus_meas hg q C))

lemma layer_meas (hg : Measurable g) (q r : ℕ) (π : Perm ι) :
    Measurable (layer q g r π) := coeff_meas hg q r _

lemma mark_meas (hg : Measurable g) (q r : ℕ) (π : Perm ι) (i : ι) :
    Measurable (mark q g r π i) :=
  measurable_const.mul ((bonus_meas hg q _).mul (coeff_meas hg q r _))

end Bulk.Littoral
