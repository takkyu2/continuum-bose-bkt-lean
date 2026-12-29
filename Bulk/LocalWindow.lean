module

public import Bulk.LocalPatch

/-! # An open set of short translations with a common lower density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

open Metric Set

structure Window (w : Space → ℝ≥0∞) (r : ℝ) where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1
  K : Set Space
  compact : IsCompact K
  active : ∀ x ∈ K, ENNReal.ofReal η ≤ w x
  U : Set Space
  meas : MeasurableSet U
  short : U ⊆ ball 0 r
  mass : 0 < volume.real U
  half : volume.real U ≤ 2 * volume.real K
  δ : ℝ
  gap : 0 < δ
  room : ∀ y : Space, ‖y‖ < δ → (fun z => z + y) ⁻¹' K ⊆ U

variable {w : Space → ℝ≥0∞} {r : ℝ}

theorem window (hw : Measurable w)
    (h : 0 < volume {z : Space | ‖z‖ < r ∧ 0 < w z}) : Nonempty (Window w r) := by
  obtain ⟨η,K,hη,hη₁,hK,hp,hsub,hh⟩ := patch hw h
  have hf : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have h₁ : volume K < volume K + volume K := ENNReal.lt_add_right hf hp.ne'
  obtain ⟨V,hV,ho,h₀⟩ := K.exists_isOpen_lt_of_lt _ h₁
  let U := V ∩ ball (0:Space) r
  have hi : K ⊆ U := subset_inter hV hsub
  have hu : IsOpen U := ho.inter isOpen_ball
  obtain ⟨d,hd,hm⟩ := hK.exists_thickening_subset_open hu hi
  have ht : volume U ≤ volume K + volume K :=
    (measure_mono (show U ⊆ V from Set.inter_subset_left)).trans h₀.le
  refine ⟨⟨η,hη,hη₁,K,hK,hh,U,hu.measurableSet,Set.inter_subset_right,?_,?_,d,hd,?_⟩⟩
  · exact ENNReal.toReal_pos (hp.trans_le (measure_mono hi)).ne'
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hf⟩) ht)
  · have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,hf⟩) ht
    rwa [ENNReal.toReal_add hf hf,← two_mul] at hle
  · intro y hy z hz
    exact hm (mem_thickening_iff.mpr ⟨z+y,hz,by simpa [dist_eq_norm] using hy⟩)

lemma Window.fin (u : Window w r) : volume u.U ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono u.short) measure_ball_lt_top).ne

end Bulk.Local
