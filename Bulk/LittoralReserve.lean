module

public import Bulk.LittoralDecline

/-! # Paying for later short loops without a uniform bound on the bath -/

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


structure Control (G : Model S) (q : ℕ) (g w : S → ℝ) (δ : ℝ) : Prop where
  mg : Measurable g
  mw : Measurable w
  pg : ∀ z, 0 ≤ g z
  pw : ∀ z, 0 ≤ w z
  fin : price G q g 0 ≠ ∞
  pos : 0 ≤ δ
  short : ∀ i < q, ∀ Z : Fin (i+1) → S, price G q (field G Z) 0 ≤ ENNReal.ofReal δ

def localCost (G : Model S) (q : ℕ) (g w : S → ℝ) (X : ι → S) :=
  (price G q g (w + field G X)).toReal

def credit (G : Model S) (q : ℕ) (g w : S → ℝ) (δ : ℝ) (l : ℕ) (X : ι → S) :=
  max 0 (localCost G q g w X - l*δ)

def reserve (G : Model S) (q : ℕ) (g w : S → ℝ) (δ : ℝ) (l : ℕ) (F : Obs S) : Obs S :=
  fun ι _ _ π X => (ENNReal.ofReal (credit G q g w δ l X))^l * F ι π X

lemma Control.legal (h : Control G q g w δ) (l : ℕ) (hF : Legal F) :
    Legal (reserve G q g w δ l F) where
  meas := by
    intro ι _ _ π
    have hm := (price_meas G q h.mg h.mw ι).ennreal_toReal
    exact (((measurable_const.max (hm.sub measurable_const)).ennreal_ofReal).pow_const l).mul
      (hF.meas π)
  symm := by
    intro ι κ _ _ _ _ e π Y
    simp only [reserve,credit,localCost,field_map G e Y,hF.symm e π Y]

omit [DecidableEq ι] in
lemma Control.finite (h : Control G q g w δ) (X : ι → S) :
    price G q g (w + field G X) ≠ ∞ :=
  ne_top_of_le_ne_top h.fin (price_le G g q (fun z => add_nonneg (h.pw z) (field_nn G X z)))

omit [DecidableEq ι] in
lemma Control.spend (h : Control G q g w δ) (X : ι → S) (l : ℕ) :
    ENNReal.ofReal (credit G q g w δ l X) ≤ price G q g (w + field G X) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_toReal_le
  exact max_le ENNReal.toReal_nonneg (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) h.pos))

omit [DecidableEq ι] in
lemma Control.deduct (h : Control G q g w δ) (X : ι → S) (l : ℕ)
    (hi : i < q) (Z : Fin (i+1) → S) :
    credit G q g w δ (l+1) X ≤ credit G q g w δ l (Sum.elim Z X) := by
  have he := (decline (w:=w+field G X) G g q (field_meas G Z)
    (fun z => add_nonneg (h.pw z) (field_nn G X z)) (field_nn G Z)).trans
    (add_le_add le_rfl (h.short i hi Z))
  rw [add_assoc,add_comm (field G X),← field_join] at he
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨h.finite (Sum.elim Z X),ENNReal.ofReal_ne_top⟩) he
  rw [ENNReal.toReal_add (h.finite _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal h.pos] at ht
  unfold credit localCost
  push_cast
  exact max_le_max le_rfl (by linarith)

lemma reserve_step (h : Control G q g w δ) (hF : Legal F)
    (hR : ∀ n ≤ N, ∀ i < q, ∀ (π : Perm (Fin n)) X Z, F _ π X ≤ refund F g w i π X Z)
    (hn : m+q ≤ N) (r l : ℕ) :
    total G m (tier q g r (reserve G q g w δ (l+1) F)) ≤
      ((r+1:ℕ):ℝ≥0∞) * total G N (tier q g (r+1) (reserve G q g w δ l F)) := by
  let V : Obs S := fun ι _ _ π X => (ENNReal.ofReal (credit G q g w δ (l+1) X))^l * F ι π X
  have hv : Legal V := by
    refine ⟨?_,?_⟩
    · intro ι _ _ π
      have hm := (price_meas G q h.mg h.mw ι).ennreal_toReal
      exact (((measurable_const.max (hm.sub measurable_const)).ennreal_ofReal).pow_const l).mul
        (hF.meas π)
    · intro ι κ _ _ _ _ e π Y
      simp only [V,credit,localCost,field_map G e Y,hF.symm e π Y]
  have hu : ∀ n ≤ m, ∀ i < q, ∀ (π : Perm (Fin n)) X Z,
      V _ π X ≤ refund (reserve G q g w δ l F) g w i π X Z := by
    intro n hn' i hi π X Z
    unfold refund reserve
    rw [mul_left_comm]
    exact mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (h.deduct X l hi Z)) _)
      (hR n (by omega) i hi π X Z)
  refine le_trans ?_ (lower G h.mg h.mw (h.legal l hF) hv hn hu r)
  refine total_mono fun n _ π X => ?_
  unfold pay tier reserve V
  rw [pow_succ']
  exact (le_of_eq (by ring : _ = ENNReal.ofReal (credit G q g w δ (l+1) X) *
    ((ENNReal.ofReal (credit G q g w δ (l+1) X)^l * F _ π X) * layer q g r π X))).trans
      (mul_le_mul_left (h.spend X _) _)

end Bulk.Littoral
