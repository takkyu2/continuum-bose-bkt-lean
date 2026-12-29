module

public import Bulk.LagoonDisk

/-! # Spatial loss when a prefix leaves a doubled ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lagoon
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}

lemma far_norm (hi : Inside L s o p) (he : ¬Inside L (2*s) o y) (u : Fin 3 → ℤ) :
    s ≤ ‖y-p+period L u‖ := by
  have hm := Choice.torusNorm_triangle L (p-o) (y-p+period L u)
  rw [show p-o+(y-p+period L u) = y-o+period L u by abel,Choice.torusNorm_add_period] at hm
  unfold Inside at hi he
  linarith

lemma heat_loss (ht : 0 < t) (hs : 0 < s) (hr : 16*√t ≤ ε*s) (hy : s ≤ ‖y‖) :
    Bulk.heat t y ≤ ε * Bulk.heat (2*t) y := by
  have hp := Unfold.heat_nonneg ht y
  have hq := Unfold.heat_nonneg (show 0 < 2*t by positivity) y
  apply le_of_mul_le_mul_right _ hs
  linarith [movement ht y,mul_le_mul_of_nonneg_right hr hq,mul_le_mul_of_nonneg_left hy hp]

lemma jump_loss (ht : 0 < t) (hs : 0 < s) (hr : 16*√t ≤ ε*s)
    (hi : Inside L s o p) (y : Space) :
    hop L t p y * outside L s o y ≤ ENNReal.ofReal ε * hop L (2*t) p y := by
  by_cases he : Inside L (2*s) o y
  · simp [outside,he]
  have he' : 0 ≤ ε := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ 16*√t).trans hr) hs
  simp only [outside,if_neg he,mul_one,hop,pheat,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← ENNReal.ofReal_mul he']
  exact ENNReal.ofReal_le_ofReal (heat_loss ht hs hr (far_norm hi he u))

end Bulk.Lagoon
