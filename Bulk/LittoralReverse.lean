module

public import Bulk.LittoralFee

/-! # Reverse comparison after summing across a controlled particle interval -/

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


lemma part_add (G : Model S) (n : ℕ) (P Q : Perm (Fin n) → (Fin n → S) → ℝ≥0∞)
    (hp : ∀ π, Measurable (P π)) :
    part G n (fun π X => P π X + Q π X) = part G n P + part G n Q := by
  rw [part,part,part,← mul_add,← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  erw [← lintegral_add_left ((dens_meas G.links G.pair π).mul (hp π))]
  exact lintegral_congr fun _ => mul_add ..

lemma total_add (G : Model S) (N : ℕ) (F U : Obs S)
    (hf : ∀ n, ∀ (π : Perm (Fin n)), Measurable (F _ π)) :
    total G N (fun ι _ _ π X => F ι π X + U ι π X) = total G N F + total G N U := by
  rw [total,total,total,← sum_add_distrib]
  exact sum_congr rfl fun n _ => part_add G n (F _) (U _) (hf n)

theorem reverse_bound (C : ℝ) : ∃ p : ℕ, 1 ≤ p ∧
    ∀ {S : Type} [MeasurableSpace S] {G : Model S} {g w : S → ℝ} {F : Obs S}
      {δ : ℝ} {q m N : ℕ},
      Control G q g w δ → p*δ ≤ 1 → fee G q g ≤ C → Legal F →
      Lifts q N F g w → m+p*q ≤ N → p ≤ N+1 →
      total G m F ≤
        total G m (fun ι _ _ π X => disturbance G q g (w+field G X) * F ι π X) +
          2*fac (1-fee G q g) * total G N (raised q g F) := by
  obtain ⟨p,hp,hcut⟩ := cutoff C
  refine ⟨p,hp,?_⟩
  intro S _ G g w F δ q m N h hd hc hF hR hn hp'
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (lift_sum h hF hR hn hp') _))
  rw [total_mul _ _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (fac_fin _)),← total_add G m]
  · refine total_mono (fun n _ π X => ?_)
    rw [← mul_assoc,← add_mul]
    exact le_mul_of_one_le_left' (h.save hd hc hcut X)
  intro n π
  exact (disturbance_meas G q h.mg h.mw _).mul (hF.meas π)

end Bulk.Littoral
