module

public import Bulk.RibbonFlow

/-! # Resampling and switching inside a sector of fixed marked positions -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)

  [Fintype ι] {π : Perm ι} {k : ℕ} {A P D : Finset ι} {e : ι × ι}
  {W : Set (ι → S)}

structure Fixed (P : Finset ι) (W : Set (ι → S)) : Prop where
  meas : MeasurableSet W
  keep : ∀ (X Y : ι → S), (∀ i ∈ P, X i = Y i) → (X ∈ W ↔ Y ∈ W)

def sectionOf (P : Finset ι) (k : ℕ) (A : Finset ι) :=
  univ.filter fun π : Perm ι => active π P k = A

@[simp] lemma section_mem : π ∈ sectionOf P k A ↔ active π P k = A := by
  simp [sectionOf]

lemma section_act (h : π ∈ sectionOf P k A) {D : Finset ι} (hd : D ⊆ A) :
    D ⊆ active π P k := by rwa [section_mem.mp h]

lemma section_turn (he : ends e ⊆ A) (h : π ∈ sectionOf P k A) :
    turn π e ∈ sectionOf P k A :=
  section_mem.mpr ((turn_active (section_act h he)).trans (section_mem.mp h))

lemma switch_sum (P : Finset ι) (k : ℕ) (he : ends e ⊆ A) (f : Perm ι → ℝ) :
    ∑ π ∈ sectionOf P k A, f (turn π e) = ∑ π ∈ sectionOf P k A, f π := by
  refine sum_bij' (fun π _ => turn π e) (fun π _ => turn π e) (fun _ h => section_turn he h)
    (fun _ h => section_turn he h) (fun _ _ => turn_twice _ _) (fun _ _ => turn_twice _ _)
    (fun _ _ => rfl)

omit [DecidableEq ι] [Fintype ι] in
lemma Nice.restrict {f : (ι → S) → ℝ} (hf : Nice f) (h : MeasurableSet W) : Nice (W.indicator f) := by
  obtain ⟨C,hc,hu⟩ := hf.upper
  refine ⟨hf.meas.indicator h,C,fun X => ?_⟩
  by_cases hx : X ∈ W
  · simpa [hx] using hu X
  simp [hx,hc]

lemma fresh_restrict {f : (ι → S) → ℝ} (hf : Nice f) (hw : Fixed P W) (hd : Disjoint D P) :
    (∫ X in W, fresh G.law D f X ∂joint ι G.law) = ∫ X in W, f X ∂joint ι G.law := by
  have he : W.indicator (fresh G.law D f) = fresh G.law D (W.indicator f) := by
    funext X
    have hh (Y : ι → S) : reset D X Y ∈ W ↔ X ∈ W :=
      hw.keep _ _ (fun _ hi => reset_out (fun hm => disjoint_left.mp hd hm hi))
    by_cases hx : X ∈ W <;> simp [Set.indicator,fresh,hh,hx]
  rw [← integral_indicator hw.meas,← integral_indicator hw.meas,he,
    integral_fresh G.law _ (hf.restrict hw.meas)]

def total (P : Finset ι) (k : ℕ) (A : Finset ι) (W : Set (ι → S))
    (F : Perm ι → (ι → S) → ℝ) :=
  ∑ π ∈ sectionOf P k A, ∫ X in W, F π X ∂joint ι G.law

lemma total_mono {F H : Perm ι → (ι → S) → ℝ} (hw : Fixed P W)
    (hf : ∀ π, Nice (F π)) (hh : ∀ π, Nice (H π))
    (h : ∀ π ∈ sectionOf P k A, ∀ X ∈ W, F π X ≤ H π X) :
    total G P k A W F ≤ total G P k A W H :=
  sum_le_sum fun π hπ => setIntegral_mono_on ((hf π).int _) ((hh π).int _) hw.meas (h π hπ)

lemma total_switch {F H : Perm ι → (ι → S) → ℝ} (hw : Fixed P W) (he : ends e ⊆ A)
    (hf : ∀ π, Nice (F π)) (hh : ∀ π, Nice (H π))
    (h : ∀ π ∈ sectionOf P k A, ∀ X ∈ W,
      fresh G.law (middle π k (ends e)) (F π) X +
        fresh G.law (middle (turn π e) k (ends e)) (F (turn π e)) X ≤
      fresh G.law (middle π k (ends e)) (H π) X +
        fresh G.law (middle (turn π e) k (ends e)) (H (turn π e)) X) :
    total G P k A W F ≤ total G P k A W H := by
  let U (f : Perm ι → (ι → S) → ℝ) (π : Perm ι) := fresh G.law (middle π k (ends e)) (f π)
  have eq (f : Perm ι → (ι → S) → ℝ) (hm : ∀ π, Nice (f π)) :
      total G P k A W (fun π X => U f π X + U f (turn π e) X) =
        total G P k A W f + total G P k A W f := by
    have hi (π) := (fresh_nice G.law (middle π k (ends e)) (hm π)).int
      ((joint ι G.law).restrict W)
    have hr : total G P k A W (U f) = total G P k A W f :=
      sum_congr rfl (fun π hπ => fresh_restrict G (hm π) hw (middle_P (section_act hπ he)))
    rw [← hr]
    unfold total
    simp only [U,integral_add (hi _) (hi _),sum_add_distrib]
    exact congrArg (_ + ·) (switch_sum P k he (fun π => ∫ X in W, U f π X ∂joint ι G.law))
  have ht := total_mono G (k:=k) (A:=A) (F:=fun π X => U F π X + U F (turn π e) X)
    (H:=fun π X => U H π X + U H (turn π e) X) hw
    (fun π => (fresh_nice _ _ (hf _)).add (fresh_nice _ _ (hf _)))
    (fun π => (fresh_nice _ _ (hh _)).add (fresh_nice _ _ (hh _))) h
  rw [eq F hf,eq H hh] at ht
  linarith

end Bulk.Ribbon
