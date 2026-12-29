module

public import Bulk.StraitKeep

/-! # Restoring long interactions with a matched free short-cycle cost -/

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

def earnedBack (G : Model S) (A l q : ℕ) (g w : S → ℝ) (H B : ℝ) : Obs S :=
  fun ι _ _ _ X => if A ≤ l+Fintype.card ι then fac (-amt (g+w) X) *
    (ENNReal.ofReal H * disturbance G q g (w+field G X) +
      2*fac 1*fac (B+amt g X-fee G q g)) else 0

def Reverse (C : ℝ) (p : ℕ) :=
  ∀ {S : Type} [MeasurableSpace S] {G : Model S} {g w : S → ℝ} {F : Obs S}
      {δ : ℝ} {q m N : ℕ},
      Control G q g w δ → p*δ ≤ 1 → fee G q g ≤ C → Legal F →
      Lifts q N F g w → m+p*q ≤ N → p ≤ N+1 →
      total G m F ≤
        total G m (fun ι _ _ π X => disturbance G q g (w+field G X) * F ι π X) +
          2*fac (1-fee G q g) * total G N (raised q g F)

lemma repay (G : Model S) (A l q : ℕ) (g w : S → ℝ) (H B : ℝ) (π : Perm ι) (X : ι → S) :
    disturbance G q g (w+field G X) * keep A l q g w H B _ π X +
      2*fac (1-fee G q g)*raised q g (keep A l q g w H B) _ π X ≤
      earnedBack G A l q g w H B _ π X := by
  by_cases h : A ≤ l+Fintype.card ι
  · simp only [keep,raised,earnedBack,h,↓reduceIte]
    rw [mul_add (fac ..)]
    refine add_le_add ((mul_le_mul_right (mul_le_mul_right (min_le_left _ _) _) _).trans_eq
      (by ring)) ?_
    have he (x : ℝ) : clip H x ≤ fac x := (min_le_right ..).trans
      (ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp x]))
    refine (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right (he _) _) _) _).trans_eq ?_
    rw [mul_assoc (fac ..),fac_mul,sub_add_cancel]
    rw [show 2*fac (1-fee G q g)*(fac (-amt (g+w) X)*fac (B+amt g X)) =
      fac (-amt (g+w) X)*(2*(fac (1-fee G q g)*fac (B+amt g X))) by ring,
      fac_mul,mul_assoc 2 (fac 1),fac_mul]
    rw [show 1-fee G q g+(B+amt g X) = 1+(B+amt g X-fee G q g) by ring]
  simp [keep,raised,earnedBack,h]

lemma restore (hR : Reverse C p) (h : Control G q g w δ)
    (hd : p*δ ≤ 1) (hc : fee G q g ≤ C) (hn : m+p*q ≤ N) (hp : p ≤ N+1)
    (A l : ℕ) (H B : ℝ) :
    total G m (keep A l q g w H B) ≤ total G N (earnedBack G A l q g w H B) := by
  have hf := keep_legal h.mg h.mw A l q H B
  refine (hR h hd hc hf (keep_lifts A l q N g w H B) hn hp).trans ?_
  have hm : m ≤ N := by omega
  have ht (P : Obs S) : total G m P ≤ total G N P :=
    sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hm))
  refine le_trans (add_le_add (ht _) le_rfl) ?_
  rw [total_mul _ _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (fac_fin _)),← total_add G N]
  · exact total_mono fun _ _ π X => repay G A l q g w H B π X
  intro n π
  exact (disturbance_meas G q h.mg h.mw _).mul (hf.meas π)

end Bulk.Strait
