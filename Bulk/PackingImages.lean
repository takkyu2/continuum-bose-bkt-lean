module

public import Bulk.PackingHeat
public import Bulk.Pair

/-! # Combining images and separated endpoints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

/-- Packing applies also to distinct translates of the same centre. -/
lemma translated [Fintype ι] (hL : 2 < L) (ht : 0 < t) (hr : 0 < r)
    (htr : r ≤ √t) (hr1 : r ≤ 1) (hrζ : 2*r ≤ ζ) (e : ι → Space)
    (hsep : ∀ i k, i ≠ k → ζ < torusNorm L (e i - e k)) (x : Space) :
    ∑ i, ∑' u, ENNReal.ofReal (heat t (x-(e i + period L u))) ≤ ENNReal.ofReal (K / r^3) := by
  have he : (∑' p : ι × (Fin 3 → ℤ), ENNReal.ofReal (heat t (x-(e p.1 + period L p.2)))) =
      ∑ i, ∑' u, ENNReal.ofReal (heat t (x-(e i + period L u))) := by
    rw [ENNReal.tsum_prod (f := fun i u => ENNReal.ofReal (heat t (x-(e i + period L u)))),tsum_fintype]
  rw [← he]
  apply packing ht hr htr
  rintro ⟨i,u⟩ ⟨k,w⟩ hne
  refine Set.disjoint_left.mpr (fun y hi hk => ?_)
  simp only [mem_ball,dist_eq_norm] at hi hk
  by_cases he : i = k
  · subst k
    rw [show y - (x-(e i + period L u)) = y-x+e i+period L u by abel] at hi
    rw [show y - (x-(e i + period L w)) = y-x+e i+period L w by abel] at hk
    have h := Soft.image_unique hL (hi.le.trans hr1) (hk.le.trans hr1)
    exact hne (by rw [h])
  · have hh := Choice.torusNorm_le L (e i + period L u - (e k + period L w)) 0
    rw [period_zero,add_zero,Choice.torusNorm_sub_period] at hh
    have H := norm_sub_le (y - (x-(e i+period L u))) (y - (x-(e k+period L w)))
    rw [show y - (x-(e i+period L u)) - (y - (x-(e k+period L w))) =
      e i+period L u-(e k+period L w) by abel] at H
    linarith only [hsep i k he,hh,H,hi,hk,hrζ]

end Bulk.Packing
