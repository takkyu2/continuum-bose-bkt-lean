module

public import Bulk.LittoralReserve

/-! # A lower bound with a cost measured before any cycles are added -/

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


def Lifts (q N : ℕ) (F : Obs S) (g w : S → ℝ) : Prop :=
  ∀ n ≤ N, ∀ i < q, ∀ (π : Perm (Fin n)) X Z, F _ π X ≤ refund F g w i π X Z

lemma cascade (h : Control G q g w δ) (hF : Legal F)
    (hR : Lifts q N F g w) (hn : m+l*q ≤ N) (r : ℕ) :
    (r ! : ℝ≥0∞) * total G m (tier q g r (reserve G q g w δ l F)) ≤
      ((r+l)! : ℝ≥0∞) * total G N (tier q g (r+l) F) := by
  induction l generalizing m r with
  | zero =>
    rw [Nat.add_zero,show reserve G q g w δ 0 F = F by
      funext ι _ _ π X;simp [reserve]]
    simp at hn
    exact mul_le_mul_right (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hn))) _
  | succ l ih =>
    rw [Nat.succ_mul] at hn
    have hm : m+q ≤ N := by omega
    have ht := reserve_step h hF (N:=m+q) (fun n hn => hR n (hn.trans hm))
      (le_refl (m+q)) r l
    have he := ih (m:=m+q) (by omega) (r+1)
    rw [show r+1+l=r+(l+1) by omega,Nat.factorial_succ,Nat.cast_mul,mul_comm _ (r ! : ℝ≥0∞),
      mul_assoc] at he
    exact (mul_le_mul_right ht _).trans he

def provision (G : Model S) (q : ℕ) (g w : S → ℝ) (δ : ℝ) (p r : ℕ) (F : Obs S) : Obs S :=
  fun ι _ _ π X => term (credit G q g w δ p X) r * F ι π X

lemma provision_legal (h : Control G q g w δ) (hF : Legal F) (p r : ℕ) :
    Legal (provision G q g w δ p r F) := by
  refine ⟨?_,?_⟩
  · intro ι _ _ π
    have hm := (price_meas G q h.mg h.mw ι).ennreal_toReal
    exact (((measurable_const.max (hm.sub measurable_const)).pow_const r).div
      measurable_const).ennreal_ofReal.mul (hF.meas π)
  · intro ι κ _ _ _ _ e π Y
    simp only [provision,credit,localCost,field_map G e Y,hF.symm e π Y]

lemma grant (h : Control G q g w δ) (hF : Legal F) (hR : Lifts q N F g w)
    (hn : m+p*q ≤ N) (hr : r ≤ p) :
    total G m (provision G q g w δ p r F) ≤ total G N (tier q g r F) := by
  have hh := cascade h hF hR ((Nat.add_le_add_left (Nat.mul_le_mul_right q hr) m).trans hn) 0
  rw [tier_zero,Nat.zero_add,Nat.factorial_zero,Nat.cast_one,one_mul] at hh
  apply (ENNReal.mul_le_mul_iff_right (a:=(r ! : ℝ≥0∞))
    (by exact_mod_cast r.factorial_ne_zero) (by simp)).mp
  rw [total_mul _ _ _ (ENNReal.natCast_ne_top _)]
  refine le_trans (total_mono fun n _ π X => ?_) hh
  unfold provision reserve term
  rw [← mul_assoc,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    mul_div_cancel₀ _ (show (r ! : ℝ) ≠ 0 by positivity),
    ENNReal.ofReal_pow (show 0 ≤ credit G q g w δ p X from le_max_left _ _)]
  refine mul_le_mul_left (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal ?_) _) _
  exact max_le_max le_rfl (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) h.pos) _)

lemma lift_sum (h : Control G q g w δ) (hF : Legal F) (hR : Lifts q N F g w)
    (hn : m+p*q ≤ N) (hp : p ≤ N+1) :
    total G m (fun ι _ _ π X => (∑ r ∈ range p, term (credit G q g w δ p X) r) * F ι π X) ≤
      total G N (raised q g F) := by
  have he := total_sum G m (fun r => provision G q g w δ p r F)
    (range p) (fun r _ => provision_legal h hF p r)
  simp only [provision,← sum_mul] at he
  rw [← he,← recover G h.mg h.pg hF]
  exact (sum_le_sum (fun r hr => grant h hF hR hn (mem_range.mp hr).le)).trans
    (sum_le_sum_of_subset (range_mono hp))

end Bulk.Littoral
