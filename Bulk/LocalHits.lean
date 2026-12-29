module

public import Bulk.LocalWindow
public import Bulk.LocalClip

/-! # A favorable translation charges a pair on the original torus -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

variable {w : Space → ℝ≥0∞} {r ρ L A : ℝ} {n m : ℕ}

def scaled (w : Space → ℝ≥0∞) (ρ : ℝ) (z : Space) := ENNReal.ofReal (1/ρ) * w z

lemma hit (u : Window w r) (he : ∀ x, w (-x) = w x) (hρ : 1 ≤ ρ)
    (hm : 1 ≤ m) (L : ℝ) {i j : Fin n} (hij : i ≠ j) (X : Fin n → Space)
    (z : Space) (hz : z + (X i - X j) ∈ u.K) :
    u.η / ρ ≤ term (scaled w ρ) L m i j (X+Pi.single i z) := by
  have hρ' := one_pos.trans_le hρ
  have hη := u.pos
  have hv : ENNReal.ofReal (u.η/ρ) ≤ scaled w ρ (z + (X i - X j)) := by
    rw [show u.η / ρ = 1/ρ * u.η by ring, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (u.active _ hz) _
  have hp (x : Space) : scaled w ρ x ≤ pairValue (scaled w ρ) L x := by
    rw [pairValue_eq (fun z => by rw [scaled,scaled,he])]
    have hz₀ : period L 0 = 0 := by ext; simp [period]
    simpa only [hz₀,add_zero] using
      le_tsum (fun y => scaled w ρ (x + period L y)) 0
  have h₁ : ENNReal.ofReal (u.η/ρ) ≤ (m : ℝ≥0∞) :=
    le_trans (ENNReal.ofReal_le_one.mpr ((div_le_one hρ').mpr (u.small.trans hρ)))
      (by exact_mod_cast hm)
  have h₂ : (X+Pi.single i z : Fin n → Space) i - (X+Pi.single i z : Fin n → Space) j = z + (X i - X j) := by
    rw [Pi.add_apply,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm hij),add_zero]
    abel
  rw [term,ite_eq_right hij,h₂]
  have H := ENNReal.toReal_mono
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (min_le_right _ _))
    (le_min (hv.trans (hp _)) h₁)
  rwa [ENNReal.toReal_ofReal (by positivity)] at H

def hits (u : Window w r) (y z : Space) : ℝ :=
  ((fun t => t+y) ⁻¹' u.K).indicator (fun _ => (1:ℝ)) z

lemma hit_bounds (u : Window w r) (y z : Space) : 0 ≤ hits u y z ∧ hits u y z ≤ 1 := by
  unfold hits Set.indicator
  split <;> simp

lemma hit_int (u : Window w r) (y : Space) : IntegrableOn (hits u y) u.U := by
  have hf : IsFiniteMeasure (volume.restrict u.U) := ⟨by rw [Measure.restrict_apply_univ];exact u.fin.lt_top⟩
  exact (integrable_const _).indicator (u.compact.measurableSet.preimage (measurable_id.add_const _))

lemma hit_mean (u : Window w r) (y : Space) (hy : ‖y‖ < u.δ) :
    ∫ z in u.U, hits u y z = volume.real u.K := by
  have hm : MeasurableSet ((fun z => z+y) ⁻¹' u.K) :=
    u.compact.measurableSet.preimage (measurable_id.add_const _)
  unfold hits
  rw [integral_indicator_const _ hm, measureReal_restrict_apply hm,
    Set.inter_eq_self_of_subset_left (u.room y hy),measureReal_def,
    measure_preimage_add_right,smul_eq_mul,mul_one]
  rfl

end Bulk.Local
