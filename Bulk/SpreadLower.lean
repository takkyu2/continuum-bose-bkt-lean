module

public import Bulk.SpreadInitial
public import Bulk.SpreadIterate

/-! # One fixed fraction of the energy detects every close particle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

variable {φ : Space → ℝ} {t q : ℝ}

def Strength (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (t q : ℝ) : Prop :=
  ∀ n : ℕ, ∃ A : ℝ, ∃ C : Rows n, Safe C L A ∧
    (∀ i j, i ≠ j → ∀ X : Fin n → Space, ‖X i - X j‖ < t/4 → 1024*q ≤ C i X) ∧
    ∀ f, IsNice L f → bill L C f ≤ 512 * formEnergy L (energy v L m) f

theorem lower (hv : Measurable v) (he : ∀ x, v (-x) = v x)
    (g : Seed φ A r M) (hb : ∀ x, ENNReal.ofReal (φ x) ≤ v x)
    (hL : 0 < L) (hm : A ≤ m) (ha : 0 ≤ A) (hr : 0 < r) (hc : A*r^2 ≤ 1)
    (ht : r ≤ t) (hM : 0 ≤ M) (hq : 8192 * vol 1 * q * t^3 ≤ M) :
    Strength v L m t q := by
  intro n
  obtain ⟨B,D,hD,hp,hd⟩ := plateau hv hL ha hr hc g (safe_clip hv ha L n m)
    (initial he g hb hm L n) (base hv ha hL n m) hM ht
  have ht0 := hr.trans_le ht
  refine ⟨B,D,hD,fun i j hij X hx => le_trans ?_ (hp i j hij X hx),hd⟩
  rw [le_div_iff₀ (vol_pos (by positivity)),vol_eq (by positivity : 0 ≤ 2*t)]
  exact le_trans (by apply le_of_eq; ring) hq

end Bulk.Spread
