module

public import Bulk.BathCost
public import Bulk.BathTriangle

/-! # An exact convolution bound at the root of the truncated ideal density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bath
open MeasureTheory Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open Finset


def w (z : ℝ) (i : ℕ) := vacuum i * z^i

lemma w_nn (hz : 0 ≤ z) (i : ℕ) : 0 ≤ w z i := mul_nonneg (Arc.vac_nn _) (by positivity)

lemma term_fold (z : ℝ) (i : ℕ) :
    w z (i+1) * cost vacuum (i+1) =
      ∑ j ∈ range i, w z (j+1) * w z (i-j) := by
  have hp := vacuum_pos (Nat.succ_pos i)
  unfold cost w foldAt
  rw [mul_comm (vacuum _),mul_assoc,mul_div_cancel₀ _ hp.ne',sum_range_succ']
  have h0 : vacuum 0 = 0 := by simp [vacuum,Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0)]
  rw [h0,zero_mul,add_zero,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [show i+1-(j+1) = i-j by omega]
  have he : z^(i+1) = z^(j+1)*z^(i-j) := by rw [← pow_add,show j+1+(i-j) = i+1 by omega]
  rw [he]
  ring

lemma budget (hz : 0 ≤ z) (B : ℕ) :
    (∑ i ∈ range B, ((i+1:ℕ):ℝ) / 2 * (w z (i+1) * cost vacuum (i+1))) ≤
      m₁ (w z) B * m₀ (w z) B := by
  simp only [term_fold,Finset.mul_sum]
  exact convolution _ (w_nn hz) B

lemma gain (hD : 0 < D) (hz : 0 ≤ z) (hs : m₀ (w z) B = D) :
    0 < m₁ (w z) B := by
  refine hD.trans_le (hs.ge.trans (sum_le_sum fun i _ => le_mul_of_one_le_left
    (w_nn hz _) (by exact_mod_cast Nat.succ_pos i)))

lemma select (hD : 0 < D) (hq : 0 < q)
    (h : ∃ B : ℕ, D < ∑ i ∈ range B, vacuum (i+1) * q^(i+1)) :
    ∃ B : ℕ, ∃ z, 0 < z ∧ z ≤ q ∧ m₀ (w z) B = D := by
  obtain ⟨B,hB⟩ := h
  have hc : Continuous fun z => m₀ (w z) B := by unfold m₀ w;fun_prop
  have h₀ : m₀ (w 0) B = 0 := by simp [m₀,w]
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hq.le hc.continuousOn
    (show D ∈ Set.Icc (m₀ (w 0) B) (m₀ (w q) B) from ⟨h₀.trans_le hD.le,hB.le⟩)
  exact ⟨B,z,lt_of_le_of_ne hz.1 (fun h => by subst z;exact hD.ne (h₀.symm.trans he)),hz.2,he⟩

end Bulk.Bath
