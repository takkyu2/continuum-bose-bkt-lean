module

public import Bulk.RotorCube
public import Bulk.TwistMask

/-! # The relative mass retained by a scalar test approaches one -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open RelayShift MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate

open Bulk.Vector Bulk.Cubic Bulk.FlagMix
open scoped ENNReal

theorem premium :
    ∃ (M : ℕ) (p : ℝ), 1 ≤ M ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ k, ∀ (n : ℕ) [NeZero n], k ≤ n →
        ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
          ∀ (z : Space) (u : ℕ), 1-δ ≤ factor (n/6) u →
            (1-δ)^4 ≤ ∫ m, fee M u (1-δ) z m ∂μ := by
  obtain ⟨M,p,hM,hp,hp1,h⟩ := most_hits
  refine ⟨M,p,hM,hp,hp1,fun δ hd hd1 => ?_⟩
  obtain ⟨k,hk⟩ := h (δ/32) (by positivity)
  refine ⟨max 2 k,fun n _ hn μ _ hμ z u hu => ?_⟩
  let B := {m : Mask n | ¬ ready M z m}
  let F (a : Fin 3) := {m : Mask n | ¬ supportedAxis M z m a}
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hs (a : Fin 3) : μ.real (F a) ≤ δ/4 := by
    refine (sparse_stack (view a) (view_inj a) {m | ¬Hits M (pole z a) m}
      hn₂ hp (by positivity : 0 < δ/32) hμ
      (fun ν _ hν => (hk n ((le_max_right _ _).trans hn) ν hν _).le)).trans ?_
    rw [show (8:ℝ) * (δ/32) = δ/4 by ring]
    exact pow_le_of_le_one (by positivity) (by linarith) (by omega)
  have hb : μ.real B ≤ δ := by
    have he : B = ⋃ a ∈ (univ:Finset (Fin 3)), F a := by ext m;simp [B,F,ready]
    rw [he]
    exact (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (fun a _ => hs a)).trans
      (by simp;linarith))
  have hm : MeasurableSet B := (Set.toFinite _).measurableSet
  have he : fee M u (1-δ) z (n:=n) = Bᶜ.indicator (fun _ => (1-δ)^3) := by
    ext m
    simp [Set.indicator,fee,B,hu]
  rw [he,integral_indicator_const _ hm.compl,smul_eq_mul,probReal_compl_eq_one_sub hm]
  rw [show 4=3+1 by decide,pow_succ']
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hb _) (pow_nonneg (sub_nonneg.mpr hd1) _)

end Bulk.Roll
