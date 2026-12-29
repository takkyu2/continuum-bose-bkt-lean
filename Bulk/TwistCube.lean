module

public import Bulk.TwistSuppress
public import Bulk.TwistReverse
public import Bulk.TwistFree

/-! # Scale a component bound to the entire fundamental cube -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal



theorem rescale (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (z : Space) (θ : ℝ) :
    twistedZ v L T n z θ = twistedZ v L T n ((θ/(2*Real.pi)) • z) (2*Real.pi) := by
  rw [twist_eq,twist_eq]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => tsum_congr fun u => ?_)
  have h : 2*Real.pi * projected ((θ/(2*Real.pi)) • z) u = θ * projected z u := by
    have hπ := Real.pi_pos
    simp only [projected,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [h]

theorem choose_axis (z : Space) (θ : ℝ) (hz : ∀ i, |θ * z i| ≤ Real.pi) :
    ∃ (w : Space) (a : Fin 3), |w a| ≤ 1/2 ∧ ‖z‖ ^ 2 * θ ^ 2 ≤ 12 * Real.pi ^ 2 * (w a)^2 ∧
      ∀ v L T n, twistedZ v L T n z θ = twistedZ v L T n w (2*Real.pi) := by
  have hπ := Real.pi_pos
  let v := (θ/(2*Real.pi)) • z
  have he (i : Fin 3) : v i = θ * z i / (2*Real.pi) := by
    dsimp [v,PiLp.smul_apply]; ring
  have h (i : Fin 3) : |v i| ≤ 1/2 := by
    rw [he, abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi),div_le_iff₀ (by positivity)]
    linarith [hz i]
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image univ (fun i => (v i)^2) univ_nonempty
  refine ⟨v,a,h a,?_,fun V L T n => rescale V L T n z θ⟩
  calc
    _ = ∑ i, 4 * Real.pi ^ 2 * (v i)^2 := by
      simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [he]
      field_simp
      ring
    _ ≤ ∑ _i : Fin 3, 4 * Real.pi ^ 2 * (v a)^2 :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (by positivity)
    _ = _ := by simp; ring

end Bulk.Vector
