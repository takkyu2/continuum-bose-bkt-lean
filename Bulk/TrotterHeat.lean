-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the Bulk heat-kernel API and Lean 4.36.0.
module

public import Bulk.Model

/-!
# The 3D heat kernel of several particles as a semigroup

Adapted to 3D (`Space = EuclideanSpace ℝ (Fin 3)`) from `Bulk.TrotterHeat`.
Positivity, measurability, the Chapman-Kolmogorov identity, continuity in time, and a local bound
by the kernel at a later time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Bulk.Trotter

theorem heat_pos {t : ℝ} (ht : 0 < t) (z : Space) : 0 < heat t z := by
  unfold heat
  have hpi := Real.pi_pos
  positivity

theorem measurable_heat (t : ℝ) : Measurable (heat t) := by
  unfold heat; fun_prop

theorem integral_gauss {b : ℝ} (hb : 0 < b) (c : Space) :
    ∫ Q : Space, Real.exp (-b * ‖Q - c‖ ^ 2) = (Real.pi / b) ^ ((3 : ℝ) / 2) := by
  rw [integral_sub_right_eq_self (fun Q : Space => Real.exp (-b * ‖Q‖ ^ 2)) c,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  simp [finrank_euclideanSpace]

/-- Completing the square in `ℝ³`. -/
theorem square_identity {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X Y Q : Space) :
    -‖Q - X‖ ^ 2 / (4 * s) + -‖Y - Q‖ ^ 2 / (4 * t) =
      -‖Y - X‖ ^ 2 / (4 * (s + t)) +
        -((s + t) / (4 * s * t)) * ‖Q - ((t / (s + t)) • X + (s / (s + t)) • Y)‖ ^ 2 := by
  have hst : s + t ≠ 0 := by positivity
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem heat_mul_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X Y Q : Space) :
    heat s (Q - X) * heat t (Y - Q) =
      heat (s + t) (Y - X) * ((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2) *
        Real.exp (-((s + t) / (4 * s * t)) *
          ‖Q - ((t / (s + t)) • X + (s / (s + t)) • Y)‖ ^ 2) := by
  have hst : 0 < s + t := by positivity
  have hpi := Real.pi_pos
  have key := congrArg Real.exp (square_identity hs ht X Y Q)
  rw [Real.exp_add, Real.exp_add] at key
  unfold heat
  have hpref :
      (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) =
        (4 * Real.pi * (s + t)) ^ (-(3 / 2 : ℝ)) *
          ((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  calc _ = ((4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(3 / 2 : ℝ))) *
        (Real.exp (-‖Q - X‖ ^ 2 / (4 * s)) * Real.exp (-‖Y - Q‖ ^ 2 / (4 * t))) := by ring
    _ = ((4 * Real.pi * (s + t)) ^ (-(3 / 2 : ℝ)) *
          ((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2)) *
        (Real.exp (-‖Y - X‖ ^ 2 / (4 * (s + t))) *
          Real.exp (-((s + t) / (4 * s * t)) *
            ‖Q - ((t / (s + t)) • X + (s / (s + t)) • Y)‖ ^ 2)) := by
      rw [hpref, key]
    _ = _ := by ring

/-- The Chapman-Kolmogorov identity for one particle in `ℝ³`. -/
theorem integral_heat_mul_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X Y : Space) :
    ∫ Q : Space, heat s (Q - X) * heat t (Y - Q) = heat (s + t) (Y - X) := by
  simp_rw [heat_mul_heat hs ht X Y]
  rw [integral_const_mul, integral_gauss (by positivity)]
  have hpi := Real.pi_pos
  have h1 : ((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2) *
      (Real.pi / ((s + t) / (4 * s * t))) ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h2 : (s + t) / (4 * Real.pi * s * t) * (Real.pi / ((s + t) / (4 * s * t))) = 1 := by
      field_simp
    rw [h2, Real.one_rpow]
  calc heat (s + t) (Y - X) * ((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2) *
        (Real.pi / ((s + t) / (4 * s * t))) ^ ((3 : ℝ) / 2)
      = heat (s + t) (Y - X) * (((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2) *
          (Real.pi / ((s + t) / (4 * s * t))) ^ ((3 : ℝ) / 2)) := by ring
    _ = heat (s + t) (Y - X) := by rw [h1, mul_one]

theorem heat_le {s σ : ℝ} (hs : 0 < s) (h1 : s / 2 ≤ σ) (h2 : σ ≤ 2 * s) (z : Space) :
    heat σ z ≤ 8 * heat (2 * s) z := by
  have hσ : 0 < σ := by linarith
  have hpi := Real.pi_pos
  unfold heat
  have e1 : (4 * Real.pi * σ) ^ (-(3 / 2 : ℝ)) ≤ 8 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
    have h8 : (8 : ℝ) = (4 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
      h8, ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have : 4 * (4 * Real.pi * (2 * s))⁻¹ = (4 * Real.pi * (s / 2))⁻¹ := by field_simp; norm_num
    rw [this]
    gcongr
  have e2 : Real.exp (-‖z‖ ^ 2 / (4 * σ)) ≤ Real.exp (-‖z‖ ^ 2 / (4 * (2 * s))) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    gcongr
  calc _ ≤ (8 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
        Real.exp (-‖z‖ ^ 2 / (4 * (2 * s))) := by gcongr
    _ = _ := by ring

theorem tendsto_heat {α : Type*} {l : Filter α} {σ : α → ℝ} {s : ℝ} (hs : 0 < s)
    (hσ : Tendsto σ l (𝓝 s)) (z : Space) : Tendsto (fun n => heat (σ n) z) l (𝓝 (heat s z)) := by
  unfold heat
  have hpi := Real.pi_pos
  refine Tendsto.mul (Tendsto.rpow_const (hσ.const_mul _) (Or.inl (by positivity))) ?_
  exact (Real.continuous_exp.tendsto _).comp
    (Tendsto.div tendsto_const_nhds (hσ.const_mul _) (by positivity))

variable {ι : Type*} [Fintype ι]

theorem freeKernel_pos {t : ℝ} (ht : 0 < t) (X Y : ι → Space) : 0 < freeKernel t X Y :=
  Finset.prod_pos fun _ _ => heat_pos ht _

theorem measurable_freeKernel (t : ℝ) :
    Measurable (Function.uncurry (freeKernel (ι := ι) t)) := by
  unfold freeKernel Function.uncurry
  refine Finset.measurable_prod _ fun i _ => (measurable_heat t).comp ?_
  fun_prop

/-- The Chapman-Kolmogorov identity for several particles in `ℝ³`. -/
theorem integral_freeKernel_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X Y : ι → Space) :
    ∫ Q, freeKernel s X Q * freeKernel t Q Y = freeKernel (s + t) X Y := by
  unfold freeKernel
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (i : ι) (q : Space) => heat s (q - X i) * heat t (Y i - q))]
  exact Finset.prod_congr rfl fun i _ => integral_heat_mul_heat hs ht _ _

theorem integrable_freeKernel_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X Y : ι → Space) :
    Integrable fun Q => freeKernel s X Q * freeKernel t Q Y := by
  by_contra hne
  have h1 := integral_undef hne
  rw [integral_freeKernel_mul hs ht] at h1
  exact (freeKernel_pos (by positivity) X Y).ne' h1

theorem freeKernel_le {s σ : ℝ} (hs : 0 < s) (h1 : s / 2 ≤ σ) (h2 : σ ≤ 2 * s)
    (X Y : ι → Space) : freeKernel σ X Y ≤ 8 ^ Fintype.card ι * freeKernel (2 * s) X Y := by
  unfold freeKernel
  calc _ ≤ ∏ i, 8 * heat (2 * s) (Y i - X i) := by
        gcongr with i
        · exact fun i _ => (heat_pos (by linarith) _).le
        · exact heat_le hs h1 h2 _
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem tendsto_freeKernel {α : Type*} {l : Filter α} {σ : α → ℝ} {s : ℝ} (hs : 0 < s)
    (hσ : Tendsto σ l (𝓝 s)) (X Y : ι → Space) :
    Tendsto (fun n => freeKernel (σ n) X Y) l (𝓝 (freeKernel s X Y)) :=
  tendsto_finsetProd _ fun _ _ => tendsto_heat hs hσ _

end Bulk.Trotter
