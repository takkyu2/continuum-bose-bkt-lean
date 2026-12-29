module

public import Gas.ShortSum

/-! # Exponential suppression of short winding cycles, without a temperature restriction -/

public section

open MeasureTheory Equiv Set Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Record

open LoopChain Disk Limit Tag

variable {ρ L T A : ℝ} {n : ℕ}

theorem grid_short (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T)
    (hn : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2) (D : ℝ) (j : ℕ) :
    ENNReal.ofReal (score L (grid ρ L T j (n+1)) (shortX D)) ≤
      (∑ k ∈ Finset.range (n+1), trunc D (k+1) *
        ENNReal.ofReal (L^2 * massSq L T (k+1) * insertionCost ρ T 2 ^ (k+1))) *
        torusPart (disk ρ) L T 1 j (n+1) := by
  refine (score_le ρ hL hT j (short_unit D) (trunc D) xwind (short_le D)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hr := ratio_many hρ hL hT (by norm_num : (0:ℝ)<2) 1 j (n+1) hn (k+1) (by omega)
  rw [Nat.add_sub_add_right] at hr
  rw [loop_eq hL hT j k,mul_assoc,ENNReal.ofReal_mul
    (mul_nonneg (sq_nonneg _) (massSq_nonneg L hT (k+1))),mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right hr _) _

theorem shortX_bound (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ ∀ L, 1 ≤ L → ∀ n : ℕ, ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2 →
      boseMean ρ L T (n+1) (shortX (ε*L)) ≤ C * Real.exp (-c*L) := by
  have hρp := one_pos.trans_le hρ
  obtain ⟨ε,C,c,hε,hC,hc,h⟩ := short_sum hT (cost_pos hρp hT (by norm_num : (0:ℝ) < 2))
  refine ⟨ε,C,c,hε,hC,hc,fun L hL n hn => ?_⟩
  have hL0 := one_pos.trans_le hL
  rw [score_mean,div_le_iff₀ (partition_pos hρ hL0 hT _)]
  refine le_of_tendsto_of_tendsto' (tendsto_score hρ hL0 hT (short_unit _))
    ((grid_part_limit hρ hL0 hT _).const_mul _) fun j => ?_
  have hm : 0 ≤ mass L (grid ρ L T j (n+1)) (fun _ => 1) :=
    mass_nonneg (L := L) (isDominated_gridKernel (ι := Fin (n+1)) (measurable_disk ρ) L
    (one_div_pos.mpr hT) 1 j) (F := fun _ => 1) (fun _ => zero_le_one)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hm)).mp
  rw [ENNReal.ofReal_mul (by positivity),← grid_part ρ hL0 hT]
  exact (grid_short hρp hL0 hT hn (ε*L) j).trans (mul_le_mul_left (h L hL n) _)

end BoseGas2D.Gas.Record
