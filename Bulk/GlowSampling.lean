-- The exponential moment argument adapts Bulk.Marks (Dave Goel, Apache-2.0).
module

public import Bulk.BeaconCount
public import Bulk.FlagProbabilityMarks

/-! # Bernoulli sampling with an adjustable cap and no lower restriction on the desired precision -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Glow
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D : ℝ}


open FlagProbability
variable {a : ℝ}

lemma mark_bound (ha0 : 0 < a)
    (ha : Real.exp (M - c*a/2) ≤ p/3)
    (hb : Real.exp (Real.exp (2 * (121^3 : ℕ)) * C * a - K) ≤ p/3) :
    MarkBound c C p (121^3) M a K := by
  intro ι _ _ μ hμ κ _ V S A B hS hSc hA hB hAD hBD
  have hμ0 := ha0.trans_le hμ
  have hJ0 := ha0
  have hw : ∀ σ : Finset ι, 0 ≤ markWeight (a / μ) σ := fun σ =>
    Marks.markWeight_nonneg (div_pos ha0 hμ0).le ((div_le_one hμ0).mpr hμ) σ
  set F : Finset ι → ℝ := fun σ => ∏ v ∈ V, (Real.exp (M - (σ ∩ S v).card) +
    (Real.exp ((σ ∩ A v).card - K) + Real.exp ((σ ∩ B v).card - K))) with hF
  have hF0 : ∀ σ, 0 ≤ F σ := fun σ => Finset.prod_nonneg fun v _ => by positivity
  calc _ ≤ ∑ σ : Finset ι with ∀ v ∈ V,
              (σ ∩ S v).card < M ∨ K < (σ ∩ A v).card ∨ K < (σ ∩ B v).card,
            markWeight (a / μ) σ * F σ := by
        refine Finset.sum_le_sum fun σ hσ => ?_
        exact le_mul_of_one_le_right (hw σ)
          (Marks.one_le_prod_of_fail (Finset.mem_filter.1 hσ).2)
    _ ≤ ∑ σ : Finset ι, markWeight (a / μ) σ * F σ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun σ _ _ => mul_nonneg (hw σ) (hF0 σ)
    _ ≤ _ := Marks.sum_markWeight_mul_prod_add_le hJ0 hμ hS hSc hA hB hAD hBD
    _ ≤ p ^ V.card := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        linarith only [ha,hb]

/-- Choose the bound on K/a first. Then either the required number of choices or
the lower bound on a may be arbitrarily large. -/
theorem sample (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ F : ℝ, 0 < F ∧ ∀ (M : ℕ) (p l : ℝ), 0 < p → ∃ (a : ℝ) (K : ℕ),
      1 ≤ a ∧ l ≤ a ∧ (0:ℝ) < K ∧ (K:ℝ) ≤ F*a ∧ 2*(1+C*a) ≤ K*δ ∧
        MarkBound c C p (121^3) M a K := by
  let R := Real.exp (2 * (121^3 : ℕ)) * C
  let H := max (R+1) (2*(1+C)/δ)
  have hr : 0 < R := by unfold R;positivity
  have hh : 0 < H := lt_max_of_lt_left (by positivity)
  refine ⟨H+1,by positivity,fun M p l hp => ?_⟩
  let t := |Real.log (p/3)|
  let a := max (max 1 l) (max t (2*(M+t)/c))
  have h1 : 1 ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : l ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : t ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : 2*(M+t)/c ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have h5 : 0 < a := one_pos.trans_le h1
  let K := ⌈H*a⌉₊
  have h6 : H*a ≤ K := Nat.le_ceil _
  have h7 : (K:ℝ) < H*a+1 := Nat.ceil_lt_add_one (by positivity)
  have h8 := (mul_le_mul_of_nonneg_right (show R+1 ≤ H from le_max_left _ _) h5.le).trans h6
  refine ⟨a,K,h1,h2,lt_of_lt_of_le (by positivity) h6,by linarith,?_,?_⟩
  · have he := (div_le_iff₀ hδ).mp (show 2*(1+C)/δ ≤ H from le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_right h6 hδ.le,mul_le_mul_of_nonneg_right he h5.le,h1]
  · have ht : -Real.log (p/3) ≤ t := neg_le_abs _
    refine mark_bound h5 ?_ ?_ <;> rw [← Real.le_log_iff_exp_le (by positivity)]
    · linarith only [(div_le_iff₀ hc).mp h4,ht]
    · change R*a-K ≤ _
      linarith only [h8,h3,ht]

end Bulk.Glow
