module

public import Gas.ReturnWeight
public import Gas.Ratio

/-! # Exponential tail in the number of cells traversed by a tagged cycle -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam
open Disk
variable {ρ T u B : ℝ} {k n : ℕ} [NeZero k]

theorem choose_speed (hρ : 0 < ρ) (hT : 0 < T) :
    ∃ B : ℝ, 1 ≤ B ∧ cost T B * insertionCost ρ T 2 ≤ 1/2 := by
  let A := insertionCost ρ T 2
  have hp : 0 < A := Disk.cost_pos hρ hT (by norm_num)
  let D := 4 + 8/T + Real.log (8*A)
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  have he : Real.exp (4 + 8/T - max 1 D) ≤ (8*A)⁻¹ := by
    rw [← Real.exp_log (by positivity : 0 < 8*A),← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by unfold D; linarith [le_max_right 1 D])
  unfold cost
  change 4 * _ * A ≤ _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
    hp.le).trans_eq (by field_simp; ring)

theorem half_sum (n : ℕ) : ∑ i ∈ range (n+1), ENNReal.ofReal ((1/2:ℝ)^(i+1)) ≤ 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity),ENNReal.ofReal_le_one]
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).sum_le_tsum
    (range (n+1)) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  simp_rw [pow_succ,← sum_mul]
  linarith

namespace Mesh

variable (t : Mesh)

def partition (n : ℕ) := torusPart t.v t.L t.T t.m t.j n

theorem mass (n : ℕ) :
    (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), t.raw π (fun _ _ => 1) = t.partition n := by
  have he := t.total_const (n := n) (fun _ => 1)
  rw [Tag.z_const t.hv t.hT,ENNReal.ofReal_one,one_mul] at he
  simpa only [total,ENNReal.ofReal_one,partition] using he

theorem contribution (hL : t.L = k*u) (hu : 1 ≤ u) (hL1 : 1 ≤ t.L)
    (hρ : 0 < ρ) (hv : t.v = disk ρ)
    (hN : ((n+1 : ℕ) : ℝ) ≤ 2 * ρ * t.L^2)
    (hb : cost t.T B * insertionCost ρ t.T 2 ≤ 1/2)
    (i : ℕ) (hi : i ∈ range (n+1)) :
    ((n-i)! : ℝ≥0∞)⁻¹ * ∑ σ : Perm (Fin (n-i)),
      t.raw (sumCongr (finRotate (i+1)) σ)
        (penalty k u B (Sum.inl 0) (sumCongr (finRotate (i+1)) σ)) ≤
      ENNReal.ofReal ((1/2:ℝ)^(i+1)) *
        (ENNReal.ofReal (t.L^2) * ENNReal.ofReal (4*(t.T+1)) * t.partition (n+1)) := by
  refine (mul_le_mul_right (sum_le_sum fun σ _ => t.raw_block (l := i+1) hL hu B σ) _).trans ?_
  rw [← mul_sum,mul_left_comm,t.mass]
  have hratio : t.partition (n-i) ≤
      ENNReal.ofReal (insertionCost ρ t.T 2 ^ (i+1)) * t.partition (n+1) := by
    unfold partition
    rw [hv]
    have hs : i < n+1 := mem_range.mp hi
    simpa using ratio_many hρ t.hL t.hT (by norm_num : (0:ℝ)<2) t.m t.j (n+1) hN
      (i+1) (by omega)
  refine (mul_le_mul' (mul_le_mul_right (t.loop_bound hL1 i) _) hratio).trans ?_
  rw [mul_mul_mul_comm,← ENNReal.ofReal_mul (pow_nonneg (Seam.cost_pos _ _).le _),← mul_pow]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (mul_nonneg (Seam.cost_pos _ _).le
      (Disk.cost_pos hρ t.hT (by norm_num)).le) hb _)) _

theorem expense_bound (hL : t.L = k*u) (hu : 1 ≤ u) (hL1 : 1 ≤ t.L)
    (hρ : 0 < ρ) (hv : t.v = disk ρ)
    (hN : ((n+1 : ℕ) : ℝ) ≤ 2 * ρ * t.L^2)
    (hb : cost t.T B * insertionCost ρ t.T 2 ≤ 1/2) :
    (∑ i : Fin (n+1), t.total (n+1) (penalty k u B i)) ≤
      ENNReal.ofReal (t.L^2) * ENNReal.ofReal (4*(t.T+1)) * t.partition (n+1) := by
  rw [sum_congr rfl (fun i _ => t.penalty_same k u B i),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,t.sort_penalty]
  refine (sum_le_sum (fun i hi => t.contribution hL hu hL1 hρ hv hN hb i hi)).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left' (half_sum n)

end Mesh
end BoseGas2D.Gas.Seam
