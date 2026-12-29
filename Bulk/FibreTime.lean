module

public import Bulk.HalfScale
public import Bulk.FluxBase

/-! # Absorbing bounded local probability ratios by refining the short legs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


open Filter Topology
variable {M B e : ℝ}

lemma factor (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ (cost η ^ 2)^2 * (Real.exp (2*η))^2 ≤ e^2+1 := by
  have h : ContinuousAt (fun a : ℝ => (cost a ^ 2)^2 * Real.exp (2*a)^2) 0 := by
    unfold cost
    fun_prop (disch := norm_num)
  have hi : ∀ᶠ a : ℝ in 𝓝 0, (cost a ^ 2)^2 * Real.exp (2*a)^2 < e^2+1 :=
    h.eventually (gt_mem_nhds (by simpa [cost] using (show (1:ℝ) < e^2+1 by nlinarith)))
  obtain ⟨η,hη,ha⟩ := ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=(0:ℝ))).and
    (hi.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η,hη,ha.le⟩

lemma refine_time (hη : 0 < η) (hk : 1 ≤ B) (hM : 1 ≤ M) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D T : ℝ), 0 < D → 0 < T →
      R*T ≤ D^2 → R*(D*strength v) ≤ 1 →
      ∃ (q : ℕ) (t : ℝ), 0 < t ∧ 2^(q+3)*t = 1/T ∧ B ≤ t*D^2 ∧
        M * (17 * insertionCost v (D^3) T 2) ≤ (Real.exp (2*η)^2)^(2^(q+1)) := by
  let C := Real.exp (2*η)
  have hC : 1 < C := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨j,_,hj⟩ := exists_nat_pow_near hM hC
  obtain ⟨R,hR,hs⟩ := choose_time hη (k:=B*2^(j+1))
    (one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ one_le_two))
  refine ⟨R,hR,fun v D T hD hT hd hi => ?_⟩
  obtain ⟨q,t,ht,he,hk',hc⟩ := hs v D T hD hT hd hi
  refine ⟨q+j,t/2^(j+1),by positivity,?_,?_,?_⟩
  · rw [show q+j+3=q+2+(j+1) by omega,pow_add, mul_assoc, mul_div_cancel₀ _ (by positivity),he]
  · rwa [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  · have hj' : j+1 ≤ 2^(q+j+1) :=
      le_trans (show j+1 ≤ 2^j from Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : j ≤ q+j+1))
    have h₁ : M ≤ C^(2^(q+j+1)) := hj.le.trans (pow_le_pow_right₀ hC.le hj')
    have h₂ : 17 * insertionCost v (D^3) T 2 ≤ C^(2^(q+j+1)) :=
      hc.trans (pow_le_pow_right₀ hC.le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [pow_right_comm,sq]
    exact mul_le_mul_of_nonneg_left h₂ (one_pos.trans_le hM).le |>.trans
      (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (one_pos.trans hC).le _))

end Bulk.Half.Fibre
