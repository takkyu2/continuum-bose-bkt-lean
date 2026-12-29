module

public import Bulk.CurrentPlan
public import Bulk.ReefWidth

/-! # The number of marked links and the radius of the observation ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}

lemma turns_bound (hT : 0 < T) (hd : 0 < d) (hc : critical*(√T)^3 ≤ d) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, turns L (1/T) k 0 0 ≤ ENNReal.ofReal (2*d) := by
  filter_upwards [Cove.price hT hd k,eventually_gt_atTop 0] with L he hL
  apply le_trans _ (ENNReal.ofReal_le_ofReal (he.trans (show critical*(√T)^3+d ≤ 2*d by linarith)))
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => rate_nn hT _ _ _ _)]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [Cove.rate,ofReal_periodicHeat hL (by positivity)]
  rfl

lemma steps (hd : 0 < d) (hT : 0 < T) (h : d ≤ T) :
    ∃ k : ℕ, 0 < k ∧ 1 ≤ k * (d*(1/T)) ∧ k * (d*(1/T)) ≤ 2 := by
  let k := ⌈T/d⌉₊
  refine ⟨k,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · calc
      _ = T/d * (d*(1/T)) := by field_simp
      _ ≤ _ := by gcongr;exact Nat.le_ceil _
  have hu : (k:ℝ) ≤ 2*(T/d) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ T/d by positivity),(one_le_div hd).mpr h]
  exact (mul_le_mul_of_nonneg_right hu (show 0 ≤ d*(1/T) by positivity)).trans_eq
    (by field_simp)

lemma scale (hd : 0 < d) (hT : 0 < T) (he : 0 < ε) (he' : ε ≤ 1)
    (hk : 0 < k) (hk' : k*(d*(1/T)) ≤ 2) (hs : 32/ε ≤ s*√d) :
    √(1/T) ≤ s ∧ 16*√(k*(1/T)) ≤ ε*s := by
  have hsq := Real.sqrt_pos.mpr hd
  have hs' : 0 < s := pos_of_mul_pos_left ((by positivity : 0 < 32/ε).trans_le hs) hsq.le
  have hh : √(k*(1/T)) * √d ≤ 2 := by
    rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith⟩
  have hu : 16*√(k*(1/T)) ≤ ε*s := by
    apply le_of_mul_le_mul_right _ hsq
    linarith [(div_le_iff₀ he).mp hs]
  have ht : √(1/T) ≤ √(k*(1/T)) := Real.sqrt_le_sqrt (le_mul_of_one_le_left
    (by positivity) (by exact_mod_cast hk : (1:ℝ) ≤ k))
  exact ⟨by linarith [mul_le_of_le_one_left hs'.le he',Real.sqrt_nonneg (1/T)],hu⟩

end Bulk.Current
