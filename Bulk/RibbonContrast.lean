module

public import Bulk.RibbonMoment

/-! # Integrate an arbitrary test of the permutation before and after one exchange -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  [Fintype ι] {π : Perm ι} {k : ℕ} {A B P R T : Finset ι} {e a : ι × ι}
  {u : ℝ≥0} {c : ℝ} {X : ι → S}
  {M : List (ι × ι)} {W : Set (ι → S)}

def contrast (e : ι × ι) (F : Perm ι → ℝ) (π : Perm ι) (X : ι → S) :=
  (F π - F (turn π e)) * live G π X

lemma average_live (he : ends e ⊆ active π P k) (u : ℝ≥0) (X : ι → S) :
    fresh G.law (middle π k (ends e)) (live G π) X =
      frame G k u π e ∅ X * paid G π k (ends e) ∅ X := by
  rw [← density_empty G k u π, fresh_pay G he (empty_subset _) (by simp)]

lemma compare_contrast (he : ends e ⊆ active π P k) (hn : Near G k u c (X e.1) (X e.2))
    (F : Perm ι → ℝ) (hf : ∀ π, 0 ≤ F π ∧ F π ≤ 1) :
    fresh G.law (middle π k (ends e)) (contrast G e F π) X +
      fresh G.law (middle (turn π e) k (ends e)) (contrast G e F (turn π e)) X ≤
    fresh G.law (middle π k (ends e))
      (fun Y => 2*(deficit G k u c π e ∅ Y * live G π Y)) X +
    fresh G.law (middle (turn π e) k (ends e))
      (fun Y => 2*(deficit G k u c (turn π e) e ∅ Y * live G (turn π e) Y)) X := by
  have hh : ends e ⊆ active (turn π e) P k := by rwa [turn_active he]
  unfold contrast
  rw [fresh_scale,fresh_scale,fresh_scale,fresh_scale,
    fresh_right _ (deficit_away G he _ _ _),fresh_right _ (deficit_away G hh _ _ _),
    average_live G he u,average_live G hh u,turn_twice,frame_turn G he (empty_subset _),
    deficit_flip]
  have hh := mul_le_mul_of_nonneg_left (exchange_bound G he hn (hf π) (hf (turn π e)))
    (frame_nn G k u π e ∅ X)
  unfold both at hh
  linarith only [hh]

lemma contrast_le (hc : 0 ≤ c) (hw : Fixed P W) (he : ends e ⊆ A)
    (hn : ∀ X ∈ W, Near G k u c (X e.1) (X e.2)) (F : Perm ι → ℝ)
    (hf : ∀ π, 0 ≤ F π ∧ F π ≤ 1) :
    total G P k A W (contrast G e F) ≤
      2 * total G P k A W (fun π X => deficit G k u c π e ∅ X * live G π X) := by
  rw [← total_const]
  exact total_switch G hw he (fun π => (Nice.const _).mul (live_nice G π))
    (fun π => (Nice.const _).mul ((deficit_nice G hc _ _ _ _ _).mul (live_nice G π)))
    fun π hπ X hX => compare_contrast G (section_act hπ he) (hn _ hX) F hf

end Bulk.Ribbon
