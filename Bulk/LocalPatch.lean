module

public import Bulk.Model

/-! # Small displacements with positive interaction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

open Metric Set

def frequent (w : Space → ℝ≥0∞) : Prop :=
  ∀ r : ℝ, 0 < r → 0 < volume {z : Space | ‖z‖ < r ∧ 0 < w z}

variable {w : Space → ℝ≥0∞} {r : ℝ}

theorem of_core (h : ∀ z : Space, ‖z‖ ≤ 9/10 → w z = 1) : frequent w := by
  intro r hr
  refine (measure_ball_pos (volume : Measure Space) 0
    (by positivity : 0 < min r (9/10))).trans_le (measure_mono ?_)
  intro z hz
  rw [mem_ball,dist_zero_right,lt_min_iff] at hz
  exact ⟨hz.1,by rw [h z hz.2.le]; exact one_pos⟩

theorem patch (hw : Measurable w)
    (h : 0 < volume {z : Space | ‖z‖ < r ∧ 0 < w z}) :
    ∃ (η : ℝ) (K : Set Space), 0 < η ∧ η ≤ 1 ∧ IsCompact K ∧ 0 < volume K ∧
      K ⊆ ball 0 r ∧ ∀ x ∈ K, ENNReal.ofReal η ≤ w x := by
  let A (i : ℕ) := ball (0:Space) r ∩ {x | ENNReal.ofReal (1 / ((i:ℝ)+1)) ≤ w x}
  have hA : ∃ i, 0 < volume (A i) := by
    by_contra! hA
    apply h.ne'
    refine measure_mono_null (t := ⋃ i, A i) ?_ (measure_iUnion_null fun i => (hA i).antisymm bot_le)
    rintro x ⟨hx,hz⟩
    obtain ⟨y,_,hy,hy'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hz
    obtain ⟨i,hi⟩ := exists_nat_gt y⁻¹
    have h0 := ENNReal.ofReal_pos.mp hy
    refine mem_iUnion.mpr ⟨i,?_,(ENNReal.ofReal_le_ofReal ?_).trans hy'.le⟩
    · simpa [mem_ball] using hx
    · rw [one_div,inv_le_comm₀ (by positivity) h0]
      linarith
  obtain ⟨i,hi⟩ := hA
  have hm : MeasurableSet (A i) := measurableSet_ball.inter (measurableSet_le measurable_const hw)
  have hf : volume (A i) ≠ ⊤ := (measure_mono (show A i ⊆ ball (0:Space) r from Set.inter_subset_left)).trans_lt measure_ball_lt_top |>.ne
  obtain ⟨K,hK,hc,hp⟩ := hm.exists_lt_isCompact_of_ne_top hf hi
  exact ⟨1/((i:ℝ)+1),K,by positivity,by rw [div_le_iff₀ (by positivity)];simp,
    hc,hp,fun _ hx => (hK hx).1,fun _ hx => (hK hx).2⟩

end Bulk.Local
