module

public import Bulk.ReedCover

/-! # Charging a statistic by the sum over close roots -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reed
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C x y z M A R : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {f g : Space → ℝ≥0∞} {witness : Space → Weight} {near : Space → Space → ℝ≥0∞}
    {U V B K α β H : ℝ≥0∞}
variable {Y : Score} {psi : Space → ℝ}

lemma bill_scale (L t : ℝ) (k : ℕ) (U V R B H K α β : ℝ≥0∞) :
    bill L t k U V R B H (K*V) α β = bill L t k U 1 R B H K α β * V := by
  unfold Pond.bill; ring

lemma small_count (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hy : Fits Y f witness) (hn : (n:ℝ) ≤ A) {W : Law n} (hw : Measurable W) :
    mean L (fun P => ENNReal.ofReal (Y n P) * pay v L t W P) ≤
    ENNReal.ofReal A * mass v L t W := by
  have he := pay_meas hv hL ht hw
  change _ ≤ ENNReal.ofReal A * mean L (pay v L t W)
  rw [← mean_const L _ he]
  exact mul_le_mul_right (lintegral_mono fun P =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal ((hy.size P).trans hn)) _) _

lemma score_bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : Screen L (k*(1/T)) f g near witness B H) (hy : Fits Y f witness)
    (he : α*β = 1) (hα : α ≠ ∞) (ha : 0 < a) (hx : a ≤ x)
    (hk : 0 < k) (hA : (k:ℝ) ≤ A) (hR : (∫⁻ q in cell L, f q) ≤ U)
    (hc : bill L (1/T) k (fac (x+a)) 1 U B H K α β ≤ ENNReal.ofReal A)
    (hV : ∀ j ≤ n, mass v L (1/T) (shift x a Y j) ≤ V)
    (hK : ∀ j ≤ n, mean L (fun P => probe g P * pay v L (1/T) (shift x a Y j) P) ≤ K*V) :
    mean L (fun P => ENNReal.ofReal (Y n P) * pay v L (1/T) (shift x a Y n) P) ≤
      ENNReal.ofReal A * V := by
  have hw := shift_reg hy ha.le hx
  by_cases hn : n ≤ k
  · exact (small_count hv hL (one_div_pos.mpr hT) hy ((Nat.cast_le.mpr hn).trans hA)
      (hw.meas _)).trans (mul_le_mul_right (hV n le_rfl) _)
  obtain ⟨j,rfl⟩ : ∃ j, n = j+k+1 := ⟨n-k-1,by omega⟩
  have hu : 1 ≤ fac (x+a) := by rw [← fac_zero,fac_le];linarith
  have hh := screened (n:=j) hv hL (one_div_pos.mpr hT) h hw hu (fac_fin _)
    hk he hα hR hK (fun m hm => hV m (by omega))
  rw [bill_scale] at hh
  exact le_trans (mul_le_mul_right (lintegral_mono fun P => mul_le_mul_left (hy.roots P) _) _)
    (hh.trans (mul_le_mul_left hc _))

end Bulk.Reed
