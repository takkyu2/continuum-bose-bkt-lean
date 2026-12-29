module

public import Bulk.LocalHits

/-! # Average charge of a particle with many nearby neighbors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

variable {w : Space → ℝ≥0∞} {r ρ L A : ℝ} {n m : ℕ}

@[fun_prop] lemma single_meas (i : Fin n) :
    Measurable (fun z : Space => (Pi.single i z : Fin n → Space)) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j = i
  · subst j
    simp only [Pi.single_eq_same]
    exact measurable_id
  · simp [Pi.single_eq_of_ne hj]

lemma clip_int (u : Window w r) (hw : Measurable w) (ha : 0 ≤ A)
    (L ρ : ℝ) (m : ℕ) (i : Fin n) (X : Fin n → Space) :
    IntegrableOn (fun z => clip (scaled w ρ) L A m i (X+Pi.single i z)) u.U := by
  have hv : Measurable (scaled w ρ) := hw.const_mul _
  have hm : Measurable (fun z : Space => X + Pi.single i z) :=
    (single_meas i).const_add _
  exact Measure.integrableOn_of_bounded u.fin ((clip_meas hv L A m i).comp hm).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs];exact clip_abs ha i _)

lemma subrow {v : Space → ℝ≥0∞} {m : ℕ}
    (i : Fin n) (J : Finset (Fin n)) (X : Fin n → Space) :
    ∑ j ∈ J, term v L m i j X ≤ row v L m i X := by
  unfold row
  apply sum_le_sum_of_subset_of_nonneg (subset_univ J)
  exact fun j _ _ => term_nonneg i j X

lemma row_pay (u : Window w r) (he : ∀ x, w (-x) = w x)
    (hρ : 1 ≤ ρ) (hm : 1 ≤ m) (L : ℝ) (X : Fin n → Space)
    (i : Fin n) (J : Finset (Fin n)) (hj : i ∉ J)
    {b : ℝ} (hb : b ≤ u.η/ρ) (z : Space) :
    b * (∑ j ∈ J, hits u (X i - X j) z) ≤ row (scaled w ρ) L m i (X+Pi.single i z) := by
  have H (j : Fin n) (hj' : j ∈ J) :
      b * hits u (X i - X j) z ≤ term (scaled w ρ) L m i j (X+Pi.single i z) := by
    have h : i ≠ j := by intro e;exact hj (e.symm ▸ hj')
    unfold hits Set.indicator
    split_ifs with hz
    · rw [mul_one]
      exact hb.trans (hit u he hρ hm L h X z hz)
    · rw [mul_zero]
      exact term_nonneg _ _ _
  rw [mul_sum]
  exact (sum_le_sum H).trans (subrow i J _)

set_option maxHeartbeats 350000 in
lemma crowded (u : Window w r) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (ha : 0 < A) (hρ : 1 ≤ ρ) (hm : 1 ≤ m) (L : ℝ) (X : Fin n → Space)
    (i : Fin n) (J : Finset (Fin n)) (hj : i ∉ J)
    (hnear : ∀ j ∈ J, ‖X i - X j‖ < u.δ)
    (hJ : A * ρ / u.η ≤ J.card) :
    A * volume.real u.K ≤ ∫ z in u.U, clip (scaled w ρ) L A m i (X+Pi.single i z) := by
  have hη := u.pos
  have hρ' := one_pos.trans_le hρ
  have h₀ : (0:ℝ) < J.card := lt_of_lt_of_le (by positivity) hJ
  let b := A / J.card
  have hb : 0 < b := by unfold b;positivity
  have hb' : b ≤ u.η / ρ := by
    rw [div_le_iff₀ hη] at hJ
    unfold b
    rw [div_le_div_iff₀ h₀ hρ']
    linarith
  have hc : b * (J.card:ℝ) = A := div_mul_cancel₀ A h₀.ne'
  let G (j : Fin n) := hits u (X i - X j)
  calc
    _ = ∫ z in u.U, b * (∑ j ∈ J, G j z) := by
      rw [integral_const_mul,integral_finsetSum _ (fun j _ => hit_int u (X i - X j))]
      rw [sum_congr rfl (g:= fun _ => volume.real u.K)
        (fun j hj' => hit_mean u _ (hnear j hj')),sum_const,nsmul_eq_mul,← mul_assoc,hc]
    _ ≤ _ := by
      refine integral_mono ((integrable_finsetSum J fun j _ =>
        hit_int u (X i - X j)).const_mul b) (clip_int u hw ha.le L ρ m i X) ?_
      intro z
      refine le_min ?_ ?_
      · refine (mul_le_mul_of_nonneg_left
          (sum_le_sum (s:=J) (fun j _ => (hit_bounds u (X i - X j) z).2)) hb.le).trans_eq ?_
        simpa using hc
      exact row_pay u he hρ hm L X i J hj hb' z

end Bulk.Local
