module

public import Bulk.RotorPrice
public import Bulk.ShiftPass
public import Bulk.ShiftNarrow

/-! # Converting a uniform number of trials into a pointwise Gaussian lower bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal
open Bulk.Cut Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

lemma band_eq {ρ T L : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T) :
    width ρ T * Real.sqrt L = width 1 1 * Real.sqrt (ρ*L/T) := by
  have hs := share_pos
  unfold width
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

lemma redeem {ρ a : ℝ} (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    (hn' : (n+1:ℝ) ≤ 2*ρ*L^3) (ha : 0 < a)
    (hl : (4*(2+width 1 1)/a)^2 ≤ ρ*L/T)
    {m₀ : ℕ} (h : ∀ m : ℕ, m₀ ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      ∃ l : ℕ, 4 ≤ l ∧ a*(ρ*L/T) ≤ l ∧ (l:ℝ) ≤ ρ*L/T ∧
      ∀ (z : Space), Function.Injective (code z) → ∀ f, Cost z (2*l) f →
        ENNReal.ofReal (1/2:ℝ) * diagonal v L T m (2^p-1) (n+1) (fun _ => 1) ≤
          diagonal v L T m (2^p-1) (n+1) (fun x => f (projected z x)))
    {r : ℝ} (hr : r ≤ a*(ρ*L/T)/4) {w : Fin 3 → ℤ} (hw : inside r w) :
    fraction a (width 1 1) * Real.exp (-(12/a*r^2/(ρ*L/T))) / (Real.sqrt (ρ*L/T))^3 ≤
      windProb v L T (n+1) w := by
  obtain ⟨z,hz⟩ := coding
  have hB : 0 < ρ*L/T := by positivity
  have hw' : inside (Real.sqrt (ρ*L/T) + r) w :=
    fun i => (hw i).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  refine point_of_fare ha hB (price_atom hv hL hT hρ (Nat.succ_pos n)
    (by simpa using hn') hz (by unfold fare;positivity) ?_)
  rw [band_eq hρ hL hT]
  refine pass_price (by unfold fare;positivity) m₀ hv.measurable hL hT ?_
  intro m hm
  obtain ⟨p₀,hp⟩ := h m hm
  refine ⟨p₀,fun p hP => ?_⟩
  obtain ⟨l,h₁,h₂,h₃,hh⟩ := hp p hP
  exact earn (hh z hz _ (priced (schedule ha (width_pos one_pos one_pos) hB hl hr hw' h₁ h₂ h₃)))

end Bulk.Roll
