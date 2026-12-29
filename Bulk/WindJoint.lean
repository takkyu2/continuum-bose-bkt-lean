module

public import Bulk.WindEvent

/-! # Positive probability of a macroscopic tagged cycle with a large total winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Winding

open MeasureTheory Bulk.Vector Cut
open BoseGas2D.Gas (orbit)
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {ρ L T B : ℝ} {n : ℕ}

def tagged (n : ℕ) (d : ℝ) (π : Perm (Fin (n+1))) : Prop :=
  d*(n+1) ≤ ((orbit π 0).card : ℝ)

def tail (n : ℕ) (d r : ℝ) : Event (n+1) :=
  fun π u => tagged n d π ∧ ∃ i : Fin 3, r < |((∑ j, u j i:ℤ):ℝ)|

lemma tagged_eq (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (d : ℝ) :
    prob v L T (n:=n+1) (fun π _ => tagged n d π) =
      tagMean v L T n (fun k => if d*(n+1) ≤ (k:ℝ) then 1 else 0) := by
  unfold prob tagMean
  congr 1

theorem join (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ)
    {r C d : ℝ} (hB : 0 < B) (hd : 0 < d) (hC : 0 < C)
    (hr : 0 < r) (h₁ : r ≤ 1) (h₂ : r ≤ d/(54*C)) (hs : 1 ≤ r * Real.sqrt B)
    (ht : d ≤ tagMean v L T n (fun k => if d*(n+1) ≤ (k:ℝ) then 1 else 0))
    (hp : ∀ w, windProb v L T (n+1) w ≤ C/(Real.sqrt B)^3) :
    d/2 ≤ prob v L T (tail n d (r*Real.sqrt B)) := by
  let S := window (r * Real.sqrt B)
  have hu : prob v L T (n:=n+1) (fun _ u => ∑ j, u j ∈ S) ≤ d/2 := by
    refine (prob_set hv hL hT _ _).trans ((Finset.sum_le_sum fun w _ => hp w).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact card_cost hd hC hr h₁ h₂ hB hs
  rw [← tagged_eq] at ht
  have hm : ∀ π u, tagged n d π → tail n d (r*Real.sqrt B) π u ∨ ∑ j, u j ∈ S := by
    intro π u hπ
    by_cases hh : ∃ i : Fin 3, r * Real.sqrt B < |((∑ j, u j i:ℤ):ℝ)|
    · exact .inl ⟨hπ,hh⟩
    push Not at hh
    exact .inr (in_window (by simpa [Finset.sum_apply] using hh))
  have h := ht.trans (prob_subadditive hv hL hT (G:=tail n d (r*Real.sqrt B))
    (H:=fun _ u => ∑ j, u j ∈ S) hm)
  linarith

end Bulk.Winding
