module

public import Bulk.TideLong

/-! # Combining two position moments with a short-cycle tail -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tide
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal Fen
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}
    {f : Space → ℝ} {π : Perm (Fin n)} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

lemma pay {F G : Perm (Fin n) → Vec Space n → ℝ≥0∞} {U : Law n}
    (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hU : Measurable U)
    (h : ∀ π P, F π P ≤ fac x * U P + G π P) :
    trace hv hL hT F ≤ fac x * Pond.mass v L (1/T) U + trace hv hL hT G := by
  have ht := one_div_pos.mpr hT
  have hm : Measurable (fun P : Vec Space n => U P * symHeat v L (1/T) P P) :=
    hU.mul (phys_meas hv hL ht measurable_id measurable_id)
  unfold trace Pond.mass
  rw [← mean_const L _ hm,← mean_add L (f:=fun P => fac x * (U P * symHeat v L (1/T) P P)) (measurable_const.mul hm)]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  rw [← heat_bose hv hL ht,← mul_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  exact sum_le_sum fun π _ => by rw [← add_mul];exact mul_le_mul_left (h π P) _

lemma pay_both {F G : Perm (Fin n) → Vec Space n → ℝ≥0∞} {U V : Law n}
    (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hU : Measurable U) (hV : Measurable V)
    (h : ∀ π P, F π P ≤ fac x * U P + (fac s * V P + G π P)) :
    trace hv hL hT F ≤ fac x * Pond.mass v L (1/T) U +
      (fac s * Pond.mass v L (1/T) V + trace hv hL hT G) :=
  (pay (G:=fun π P => fac s * V P + G π P) hv hL hT hU h).trans
    (add_le_add le_rfl (pay hv hL hT hV (fun _ _ => le_rfl)))

lemma by_cases_cost (h : Separated L R O) (hR : 0 < R) (hb : b ≤ 2*R)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (π : Perm (Fin n)) (P : Vec Space n) :
    miss L R b x O k π P ≤
      fac (a*(3*x)) * fac (-a * ∑ i, zone L R O (P i)) +
      (fac (-(c*x)) * fac (c * shortage L R b O n P) + short k (zone L R O) x π P) := by
  unfold miss
  split
  · exact zero_le
  rename_i he
  by_cases hs : x ≤ Shore.total k (zone L R O) π P
  · simp only [short,hs,↓reduceIte];exact le_add_left (le_add_left le_rfl)
  by_cases hf : shortage L R b O n P ≤ x
  · have hp := not_le.mp (fun hp => he (enough h hR hb hp hf (not_le.mp hs).le))
    refine le_add_right ?_
    rw [fac_mul,← fac_zero,fac_le,neg_mul]
    linarith [mul_le_mul_of_nonneg_left hp.le ha]
  refine le_add_left (le_add_right ?_)
  rw [fac_mul,← fac_zero,fac_le]
  linarith [mul_le_mul_of_nonneg_left (not_le.mp hf).le hc]

end Bulk.Tide
