module

public import Bulk.LittoralEarn

/-! # Two estimates for successive numbers of marked cycles -/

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


def pay (G : Model S) (q r : ℕ) (g w : S → ℝ) (U : Obs S) : Obs S :=
  fun ι _ _ π X => price G q g (w+field G X) * (tier q g r U ι π X)

lemma pay_eq (G : Model S) (hg : Measurable g) (hw : Measurable w)
    (hU : Legal U) (q r n : ℕ) :
    part G n (pay G q r g w U _) =
      ∑ i ∈ range q, part G n
        (fun π X => layer q g r π X * (cost G g (w+field G X) i * U _ π X)) := by
  rw [part_sum G n (fun i π X => layer q g r π X * (cost G g (w+field G X) i * U _ π X))
    _ (fun i _ π => (layer_meas hg q r π).mul ((cost_meas G hg hw n i).mul (hU.meas π)))]
  refine congrArg (part G n) (funext fun π => funext fun X => ?_)
  simp only [pay,tier,price,← mul_sum,← sum_mul]
  ring

lemma upper (G : Model S) (hg : Measurable g) (hw : Measurable w)
    (hF : Legal F) (hU : Legal U)
    (h : ∀ n ≤ N, ∀ i < q, n+i < N → ∀ (π : Perm (Fin n)) X Z, refund F g w i π X Z ≤ U _ π X)
    (r : ℕ) :
    ((r+1:ℕ):ℝ≥0∞) * total G N (tier q g (r+1) F) ≤
    total G N (pay G q r g w U) := by
  rw [sorted hg hF,total]
  refine sum_le_sum fun n hn => ?_
  rw [pay_eq G hg hw hU]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  split
  · rename_i hN
    rw [cell_eq G hg hw hF r n hi']
    refine part_mono _ fun π X => mul_le_mul_right ?_ _
    exact (earned_mono G hg hw π X i (fun _ => bot_le)
      (h n (Nat.le_of_lt_succ (mem_range.mp hn)) i hi' hN π X)).2
  exact bot_le

lemma lower (G : Model S) (hg : Measurable g) (hw : Measurable w)
    (hF : Legal F) (hU : Legal U) (hN : m+q ≤ N)
    (h : ∀ n ≤ m, ∀ i < q, ∀ (π : Perm (Fin n)) X Z, U _ π X ≤ refund F g w i π X Z)
    (r : ℕ) :
    total G m (pay G q r g w U) ≤ ((r+1:ℕ):ℝ≥0∞) * total G N (tier q g (r+1) F) := by
  rw [sorted hg hF,total]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (by omega : m+1 ≤ N+1)))
  refine sum_le_sum fun n hn => ?_
  have hn' := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [pay_eq G hg hw hU]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [ite_eq_left (by omega : n+i < N),cell_eq G hg hw hF r n hi']
  refine part_mono _ fun π X => mul_le_mul_right ?_ _
  exact (earned_mono G hg hw π X i (h n hn' i hi' π X) (fun _ => le_top)).1

lemma tier_zero (G : Model S) (q N : ℕ) (g : S → ℝ) (F : Obs S) :
    total G N (tier q g 0 F) = total G N F := by
  simp [total,part,tier,layer]

lemma tier_legal (hg : Measurable g) (hF : Legal F) (q r : ℕ) :
    Legal (tier q g r F) where
  meas π := (hF.meas π).mul (layer_meas hg q r π)
  symm := by
    intro ι κ _ _ _ _ e π Y
    rw [tier,tier,hF.symm,layer,layer,cycles_map,coeff_map]
    have he : (fun C => bonus q g Y ((mapEmbedding e.toEmbedding).toEmbedding C)) =
        bonus q g (Y ∘ e) := funext (bonus_map e.toEmbedding _)
    rw [he]

def raised (q : ℕ) (g : S → ℝ) (F : Obs S) : Obs S :=
  fun ι _ _ π X => F ι π X * fac (Shore.total q g π X)

lemma recover (G : Model S) (hg : Measurable g) (hg' : ∀ z, 0 ≤ g z)
    (hF : Legal F) (q N : ℕ) :
    (∑ r ∈ range (N+1), total G N (tier q g r F)) = total G N (raised q g F) := by
  rw [total_sum G N (fun r => tier q g r F) _ (fun r _ => tier_legal hg hF q r)]
  unfold total
  refine sum_congr rfl fun n hn => congrArg (part G n) (funext fun π => funext fun X => ?_)
  simp only [tier,raised,← mul_sum]
  rw [layer_sum hg' (show Fintype.card (Fin n) ≤ N by
    rw [Fintype.card_fin];exact Nat.le_of_lt_succ (mem_range.mp hn))]

end Bulk.Littoral
