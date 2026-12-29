module

public import Bulk.CoveWalk

/-! # The integrated collision rate is summable after smoothing -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

structure Cover (v : Space → ℝ≥0∞) (A : ℝ) : Prop where
  pos : 0 < A
  cap : ∀ p, v p ≤ ENNReal.ofReal A
  mass : strength v ≤ A

lemma cover (hv : IsRepulsive v) : ∃ A, Cover v A := by
  obtain ⟨a,ha,h⟩ := hv.bounded
  exact ⟨max a (strength v),ha.trans_le (le_max_left _ _),fun p =>
    (h p).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),le_max_right _ _⟩

lemma larger (ht : 1 ≤ t) (X Y : Space) :
    walk t X Y ≤ ENNReal.ofReal (1/profile t) := by
  have h₀ : 0 < 1+t := by linarith
  have ht' := zero_lt_one.trans_le ht
  apply ENNReal.ofReal_le_ofReal
  refine (FreePaths.heat_le_inv ht' _).trans ?_
  refine (Real.rpow_le_rpow_of_nonpos h₀ (show 1+t ≤ 4*Real.pi*t by
    nlinarith [Real.pi_gt_three]) (by norm_num : -(3/2:ℝ) ≤ 0)).trans_eq ?_
  rw [Real.rpow_neg h₀.le, show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add h₀,Real.rpow_one,
    ← Real.sqrt_eq_rpow,profile,one_div]

lemma smooth (hv : IsRepulsive v) (hc : Cover v A) (ht : 0 < t) (X Y : Space) :
    (∫⁻ b, walk t X b * v (b-Y)) ≤ ENNReal.ofReal (4*A/profile t) := by
  have ha := hc.pos
  have hp := profile_pos ht.le
  by_cases h : t ≤ 1
  · have hu : √(1+t) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
    refine (lintegral_mono (fun b => mul_le_mul_right (hc.cap (b-Y)) (walk t X b))).trans ?_
    rw [lintegral_mul_const _ (by fun_prop),walk_int ht,one_mul]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp).mpr
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (show profile t ≤ 4 by unfold profile; nlinarith) ha.le))
  have hm : (∫⁻ b, v (b-Y)) = ENNReal.ofReal (strength v) := by
    rw [lintegral_sub_right_eq_self v,strength,ENNReal.ofReal_toReal (finite_strength hv)]
  refine (lintegral_mono (fun b => mul_le_mul_left (larger (le_of_not_ge h) X b) (v (b-Y)))).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hm,← ENNReal.ofReal_mul (by positivity),
    one_div,inv_mul_eq_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith [hc.mass]) hp.le)

end Bulk.Cove
