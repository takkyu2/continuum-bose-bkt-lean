module

public import Bulk.RibbonFace
public import Bulk.RibbonEnergy

/-! # Conditional integral of a block with its assigned interactions -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  [Fintype ι] {π : Perm ι} {k : ℕ} {A B P R T : Finset ι} {e a : ι × ι}
  {u : ℝ≥0} {c : ℝ} {X : ι → S}

def paid (π : Perm ι) (k : ℕ) (A R : Finset ι) :=
  fresh G.law (middle π k A) (fun Z =>
    route G π (clock 0 A) (zone π k A) Z *
      Real.exp (-toll G.E (middle π k A) (middle π k R) Z))

lemma paid_nice (π : Perm ι) (k : ℕ) (A R : Finset ι) :
    Nice (paid G π k A R) :=
  fresh_nice _ _ ((nice_route _ _ _ _).mul (nice_toll G.nonneg G.measurable _ _))

lemma paid_nn (π : Perm ι) (k : ℕ) (A R : Finset ι) (X : ι → S) :
    0 ≤ paid G π k A R X :=
  fresh_nn _ _ (fun _ => mul_nonneg (route_nn _ _ _ _ _) (Real.exp_pos _).le) _

lemma paid_le (π : Perm ι) (k : ℕ) (A R : Finset ι) (X : ι → S) :
    paid G π k A R X ≤ face G π k A 0 X := by
  apply fresh_mono G.law _ ((nice_route _ _ _ _).mul (nice_toll G.nonneg G.measurable _ _))
    (nice_route _ _ _ _)
  exact fun _ => mul_le_of_le_one_right (route_nn _ _ _ _ _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (toll_nn G.nonneg _ _ _)))

lemma paid_split (ha : A ⊆ active π P k) (hr : R ⊆ active π P k)
    (ht : T ⊆ active π P k) (hd : Disjoint A R) (he : Disjoint A T)
    (hu : Disjoint R T) (X : ι → S) :
    paid G π k A R X + paid G π k A T X ≤ paid G π k A ∅ X + face G π k A 0 X := by
  let W := route G π (clock 0 A) (zone π k A)
  let C := fun R : Finset ι => fun Z => W Z *
    Real.exp (-toll G.E (middle π k A) (middle π k R) Z)
  have hw : Nice W := nice_route _ _ _ _
  have hc (R : Finset ι) : Nice (C R) := hw.mul (nice_toll G.nonneg G.measurable _ _)
  unfold paid face
  rw [← fresh_add G.law _ (hc R) (hc T),← fresh_add G.law _ (hc ∅) hw]
  apply fresh_mono G.law _ ((hc _).add (hc _)) ((hc _).add hw)
  intro Y
  let Z := reset (middle π k A) X Y
  have h := toll_exp_le G.nonneg (middle_disjoint ha hr hd)
    (middle_disjoint ha ht he) (middle_disjoint hr ht hu) Z
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ W Z from route_nn _ _ _ _ _)
  simpa only [C,middle_empty,mul_add,mul_one] using hh

lemma away_fresh {D U : Finset ι} {f : (ι → S) → ℝ} (h : away U f) :
    away U (fresh G.law D f) := by
  intro X Y
  have he (Z : ι → S) : reset D (reset U X Y) Z =
      reset U (reset D X Z) (reset D Y Z) := by
    funext i
    by_cases h : i ∈ D <;> simp [reset,h]
  simp only [fresh,he,h _ _]

lemma face_away (ha : A ⊆ active π P k) (hb : B ⊆ active π P k)
    (hs : Disjoint A B) (u : ℝ≥0) :
    away (middle π k B) (face G π k A u) :=
  away_fresh G (route_away _ (zone_disjoint ha hb hs) _)

lemma paid_away (ha : A ⊆ active π P k) (hb : B ⊆ active π P k)
    (hs : Disjoint A B) (h : B ⊆ R) :
    away (middle π k B) (paid G π k A R) := by
  apply away_fresh
  apply (route_away G (zone_disjoint ha hb hs) _).mul
  exact fun X Y => congrArg (fun x => Real.exp (-x))
    ((toll_away G.E (middle π k A) (middle π k R)).mono (middle_sub π k h) X Y)

lemma face_turn (he : ends e ⊆ active π P k) (ha : A ⊆ active π P k)
    (hs : Disjoint (ends e) A) (u : ℝ≥0) :
    face G (turn π e) k A u = face G π k A u := by
  rw [face,face,middle_turn he ha (.inr hs),funext (route_turn G he ha hs _)]

lemma paid_turn (he : ends e ⊆ active π P k) (ha : A ⊆ active π P k)
    (hs : Disjoint (ends e) A) (hr : R ⊆ active π P k) (h : ends e ⊆ R) :
    paid G (turn π e) k A R = paid G π k A R := by
  unfold paid
  simp only [middle_turn he ha (.inr hs),middle_turn he hr (.inl h),route_turn G he ha hs]

end Bulk.Ribbon
