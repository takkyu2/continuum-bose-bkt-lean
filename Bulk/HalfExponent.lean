module

public import Bulk.HalfGaussian

/-! # The one-particle insertion prefactor is harmless after the dyadic root -/

@[expose] public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Bulk.Half

variable {v : Space → ℝ≥0∞} {D T η ε k t : ℝ}

lemma choose_cost (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ cost η ^ 2 * Real.exp (2 * η) ≤ 1+ε/8 := by
  have h : ContinuousAt (fun a : ℝ => cost a ^ 2 * Real.exp (2*a)) 0 := by
    unfold cost
    fun_prop (disch := norm_num)
  have hi : ∀ᶠ a : ℝ in 𝓝 0, cost a ^ 2 * Real.exp (2*a) < 1+ε/8 :=
    h.eventually (gt_mem_nhds (by simpa [cost] using (show (1:ℝ) < 1+ε/8 by linarith)))
  obtain ⟨η,hη,ha⟩ := ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=(0:ℝ))).and
    (hi.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η,hη,ha.le⟩

lemma tiny_prefactor (hη : 0 < η) {m : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hD : 0 < D) (hT : 0 < T) (hu : (1/T) * D^2 ≤ 4*m*k)
    (hb : 204*(64*k)^2 ≤ η^3*m) :
    17 * ((4*Real.pi*(1/T))^(3/2:ℝ) * 2 * D^3) ≤ Real.exp (η*m) := by
  have hm' := one_pos.trans_le hm
  have hk' := one_pos.trans_le hk
  have hp : 4*Real.pi*(1/T)*D^2 ≤ 64*m*k := by
    calc
      _ = 4 * Real.pi * ((1/T)*D^2) := by ring
      _ ≤ 4 * 4 * (4*m*k) := by gcongr; exact Real.pi_lt_four.le
      _ = _ := by ring
  have ha : 1 ≤ 64*m*k :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hm) hk
  have he : (4*Real.pi*(1/T))^(3/2:ℝ) * D^3 ≤ (64*m*k)^2 := by
    have ht : (D^2)^(3/2:ℝ) = D^3 := by
      rw [← Real.rpow_natCast_mul hD.le]
      norm_num
    rw [← ht,← Real.mul_rpow (by positivity) (by positivity)]
    refine (Real.rpow_le_rpow (by positivity) hp (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (η*m) (by positivity) 3)
  norm_num [Nat.factorial]
  rw [one_div] at he
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg m)]

lemma root_cost (v : Space → ℝ≥0∞) (hη : 0 < η) {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hk : 1 ≤ k)
    (hD : 0 < D) (hT : 0 < T) (hu : (1/T) * D^2 ≤ 4*m*k)
    (hb : 204*(64*k)^2 ≤ η^3*m) (hi : 8*k*(D*strength v) ≤ η) :
    17 * insertionCost v (D^3) T 2 ≤ Real.exp (2*η)^m := by
  have hd : 0 ≤ D*strength v := mul_nonneg hD.le ENNReal.toReal_nonneg
  have hx : 2*D^3*strength v/T ≤ η*m := by
    calc
      _ = 2 * ((1/T)*D^2) * (D*strength v) := by ring
      _ ≤ 2 * (4*m*k) * (D*strength v) := by gcongr
      _ = 8*k*(D*strength v) * m := by ring
      _ ≤ _ := by gcongr
  rw [insertionCost,← mul_assoc,← Real.exp_nat_mul,
    show (m:ℝ) * (2*η) = η*m + η*m by ring,Real.exp_add]
  exact mul_le_mul (tiny_prefactor hη hm hk hD hT hu hb) (Real.exp_le_exp.mpr hx)
    (Real.exp_pos _).le (Real.exp_pos _).le

end Bulk.Half
