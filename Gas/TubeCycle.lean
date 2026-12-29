module

public import Gas.TubeTrack
public import Gas.TubePass

/-! # The tagged length distribution has an exponential floor, also for lengths of order N -/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas
open Tube Bath

lemma Tube.tag_floor {ρ T L : ℝ} {n k : ℕ} (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T)
    (hge : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ)) (hn : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2) (hk : k ≤ n) :
    (unitMass (1/T) (trackCount ρ (1/T)) * step ρ T)^(k+1)/(4*ρ) ≤
      tagMean ρ L T n (fun l => if l = k+1 then 1 else 0) := by
  have hu := (Nat.cast_le.mpr (Nat.succ_le_succ hk)).trans hn
  have hp := returns (one_pos.trans_le hρ) hL (one_div_pos.mpr hT) hu
  unfold tagMean
  refine covered_prob hρ hL hT hge hn (fun l => if l = k+1 then 1 else 0)
    (H := fun _ => 1) ?_ ?_ hk (by simp) hp hp (fun _ => by simp)
  · intro π u; dsimp only; split <;> simp
  · intro π u; dsimp only; split <;> simp

theorem Disk.cycle_exponential {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n k : ℕ) (L : ℝ), 1 ≤ L →
      ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 → 1 ≤ k → k ≤ n+1 →
      c * Real.exp (-C*k) ≤ tagMean ρ L T n (fun l => if l = k then 1 else 0) := by
  have hρp := one_pos.trans_le hρ
  let p := unitMass (1/T) (trackCount ρ (1/T)) * step ρ T
  have hp : 0 < p := mul_pos (unitMass_pos (one_div_pos.mpr hT) _) (step_pos hρp hT)
  let a := min p (1/2)
  have ha : 0 < a := lt_min hp (by norm_num)
  have hn : Real.log a < 0 := Real.log_neg ha (by unfold a; exact (min_le_right _ _).trans_lt (by norm_num))
  refine ⟨1/(4*ρ),-Real.log a,by positivity,neg_pos.mpr hn,fun n k L hL hge hle hk hkn => ?_⟩
  obtain _ | k := k
  · omega
  have hl : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ) := by push_cast; linarith
  refine le_trans ?_ (tag_floor hρ hL hT hl (by simpa using hle) (Nat.le_of_succ_le_succ hkn))
  rw [neg_neg,mul_comm (Real.log a),Real.exp_nat_mul,Real.exp_log ha,
    div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha.le (min_le_left _ _) _) (by positivity)

end BoseGas2D.Gas
