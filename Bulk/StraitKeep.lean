module

public import Bulk.StraitCompare

/-! # The truncated interaction with long cycles is unchanged by a short arrival -/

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

omit [MeasurableSpace S] [DecidableEq ι] [DecidableEq κ] in
lemma amt_join (g : S → ℝ) (X : ι → S) (Y : κ → S) :
    amt g (Sum.elim X Y) = amt g X + amt g Y := by simp [amt,Fintype.sum_sum_type]

omit [MeasurableSpace S] [DecidableEq ι] in
lemma short_join (q : ℕ) (g : S → ℝ) (D : Fin (i+1) → S) (π : Perm ι) (X : ι → S) :
    Shore.total q g (sumCongr (finRotate (i+1)) π) (Sum.elim D X) =
      (if i+1 ≤ q then amt g D else 0) + Shore.total q g π X := by
  have he (u : ι) : (orbit (sumCongr (finRotate (i+1)) π) (Sum.inr u)).card =
      (orbit π u).card := by
    have h := BoseGas2D.Gas.Tag.mapped (π:=π) (σ:=sumCongr (finRotate (i+1)) π)
      Function.Embedding.inr (fun _ => rfl) u
    exact (congrArg Finset.card h).trans (card_map _)
  unfold Shore.total
  rw [Fintype.sum_sum_type]
  by_cases hi : i+1 ≤ q <;> simp [amt,Shore.score,BoseGas2D.Gas.Tag.card_block,he,hi]

def clip (H x : ℝ) := min (ENNReal.ofReal H) (ENNReal.ofReal x)

def keep (A l q : ℕ) (g w : S → ℝ) (H B : ℝ) : Obs S :=
  fun ι _ _ π X => if A ≤ l+Fintype.card ι then
    fac (-amt (g+w) X) * clip H (B+amt g X-Shore.total q g π X)
    else 0

lemma keep_legal (hg : Measurable g) (hw : Measurable w) (A l q : ℕ) (H B : ℝ) :
    Legal (keep A l q g w H B) where
  meas := by
    intro ι _ _ π
    change Measurable fun X => keep A l q g w H B _ π X
    unfold keep;split
    · exact (fac_meas.comp (amt_meas (hg.add hw) _).neg).mul
        (measurable_const.min (((measurable_const.add
          (amt_meas hg _)).sub (Shore.total_meas hg q π)).ennreal_ofReal))
    exact measurable_const
  symm := by
    intro ι κ _ _ _ _ e π Y
    have ha (f : S → ℝ) : amt f Y = amt f (Y ∘ e) :=
      (Equiv.sum_comp e (fun i => f (Y i))).symm
    rw [keep,keep,Shore.total_map,ha g,ha (g+w),Fintype.card_congr e]

omit [MeasurableSpace S] in
lemma keep_lifts (A l q N : ℕ) (g w : S → ℝ) (H B : ℝ) :
    Lifts q N (keep A l q g w H B) g w := by
  intro n _ i hi π X Z
  simp only [keep,refund,Fintype.card_sum,Fintype.card_fin,short_join,
    show i+1 ≤ q by omega,↓reduceIte,amt_join]
  by_cases ha : A ≤ l+n
  · rw [ite_eq_left ha,ite_eq_left (by omega),← mul_assoc,fac_mul,amt_add g w Z,
      show amt g Z+amt w Z+-(amt g Z+amt w Z+amt (g+w) X) = -amt (g+w) X by ring,
      show B+(amt g Z+amt g X)-(amt g Z+Shore.total q g π X) =
        B+amt g X-Shore.total q g π X by ring]
  rw [ite_eq_right ha];exact bot_le

end Bulk.Strait
