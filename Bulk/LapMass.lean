module

public import Bulk.LapCount

/-! # Lower bounds on the number of labels in winding cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

open Classical Winding

def carriers (L q r : ℝ) {n : ℕ} : Event n :=
  fun π u => r < q * (moving π u).card ∧ ∀ i ∈ moving π u, L ≤ q*(orbit π i).card

lemma carriers_prob (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {q r : ℝ} (n : ℕ) :
    1 ≤ Winding.prob v L T (carriers (n:=n) L q (L*r)) +
      Winding.prob v L T (running (n:=n) L q 0) +
      ∑ w ∈ window r, windProb v L T n w := by
  have htrue : Winding.prob v L T (n:=n) (fun _ _ => True) = 1 := by
    simp only [Winding.prob,if_true]
    exact mean_const hv hL hT n 1
  let E : Event n := fun π u => carriers L q (L*r) π u ∨ running L q 0 π u
  have hu := prob_subadditive hv hL hT (F:=E) (G:=carriers L q (L*r)) (H:=running L q 0)
    (fun _ _ h => h)
  rw [← htrue]
  refine le_trans (prob_subadditive hv hL hT (G:=E) (H:=fun _ u => ∑ i, u i ∈ window r) ?_)
    (add_le_add hu (prob_set hv hL hT _ _))
  intro π u _
  by_cases hh : running L q 0 π u
  · exact .inl (.inr hh)
  by_cases ha : ∃ a : Fin 3, r < |((∑ j, u j a:ℤ):ℝ)|
  · obtain ⟨a,ha⟩ := ha
    exact .inl (.inl ⟨(mul_lt_mul_of_pos_left ha hL).trans_le (carry hL hh a),long hL hh⟩)
  push Not at ha
  exact .inr (in_window (by simpa [Finset.sum_apply] using ha))

lemma count_mass (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {q r C B ε : ℝ} (n : ℕ) (hB : 0 < B) (hε : 0 < ε) (hC : 0 < C)
    (hr : 0 < r) (h₁ : r ≤ 1) (h₂ : r ≤ ε/(54*C)) (hs : 1 ≤ r*Real.sqrt B)
    (hf : Winding.prob v L T (running (n:=n) L q 0) ≤ ε/2)
    (hp : ∀ w, windProb v L T n w ≤ C/(Real.sqrt B)^3) :
    1-ε ≤ Winding.prob v L T (carriers (n:=n) L q (L*(r*Real.sqrt B))) := by
  have hw : (∑ w ∈ window (r*Real.sqrt B), windProb v L T n w) ≤ ε/2 := by
    refine (Finset.sum_le_sum fun w _ => hp w).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact card_cost hε hC hr h₁ h₂ hB hs
  linarith [carriers_prob (q:=q) (r:=r*Real.sqrt B) hv hL hT n]

end Bulk.Lap
