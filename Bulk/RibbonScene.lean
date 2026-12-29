module

public import Bulk.RibbonLevy
public import Bulk.RibbonFrame

/-! # Remove one pair of paths and pay its exponential deficit -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  [Fintype ι] {π : Perm ι} {k : ℕ} {A B P R T : Finset ι} {e a : ι × ι}
  {u : ℝ≥0} {c : ℝ} {X : ι → S}
  {M : List (ι × ι)}

def scene (k : ℕ) (u : ℝ≥0) (c : ℝ) (π : Perm ι) (R : Finset ι) (M : List (ι × ι))
    (X : ι → S) := Real.exp (levy G k u c π R M X) * density G k u π R X

lemma scene_nice (hc : 0 ≤ c) (k : ℕ) (u : ℝ≥0) (π : Perm ι) (R : Finset ι) (M : List (ι × ι)) :
    Nice (scene G k u c π R M) :=
  (levy_nice G hc k u π R M).exp.mul (density_nice _ _ _ _ _)

lemma fresh_scale (D : Finset ι) (f : (ι → S) → ℝ) (X : ι → S) (b : ℝ) :
    fresh G.law D (fun Y => b*f Y) X = b * fresh G.law D f X :=
  integral_const_mul _ _

lemma scene_first (hm : used M ⊆ active π P k) (he : ends e ⊆ active π P k)
    (hs : Disjoint (ends e) (used M)) (hr : R ⊆ active π P k) (hd : Disjoint (ends e) R)
    (u : ℝ≥0) (c : ℝ) (X : ι → S) :
    fresh G.law (middle π k (ends e)) (scene G k u c π R (e::M)) X =
      Real.exp (levy G k u c π (R ∪ ends e) M X) * frame G k u π e R X *
        (Real.exp (deficit G k u c π e R X) * paid G π k (ends e) R X) := by
  have ha : away (middle π k (ends e)) (fun Z => Real.exp (levy G k u c π R (e::M) Z)) := by
    intro Y Z
    dsimp only
    rw [levy_cons,levy_cons,deficit_away G he _ _ _ _ _,
      levy_static G hm he hs (R:=R ∪ ends e) subset_union_right _ _ _ _]
  unfold scene
  rw [fresh_right G.law ha,fresh_pay G he hr hd,levy_cons,Real.exp_add]
  ring

lemma scene_next (hm : used M ⊆ active π P k) (he : ends e ⊆ active π P k)
    (hs : Disjoint (ends e) (used M)) (hr : R ⊆ active π P k) (hd : Disjoint (ends e) R)
    (u : ℝ≥0) (c : ℝ) (X : ι → S) :
    fresh G.law (middle π k (ends e)) (scene G k u c π (R ∪ ends e) M) X =
      Real.exp (levy G k u c π (R ∪ ends e) M X) * frame G k u π e R X *
        face G π k (ends e) u X := by
  have ha : away (middle π k (ends e))
      (fun Z => Real.exp (levy G k u c π (R ∪ ends e) M Z)) :=
    fun Y Z => congrArg Real.exp (levy_static G hm he hs subset_union_right _ _ Y Z)
  unfold scene
  rw [fresh_right G.law ha,fresh_wide G he hr hd,mul_assoc]

lemma peel (hm : used M ⊆ active π P k) (he : ends e ⊆ active π P k)
    (hs : Disjoint (ends e) (used M)) (hr : R ⊆ active π P k) (hd : Disjoint (ends e) R)
    (hn : Near G k u c (X e.1) (X e.2)) :
    fresh G.law (middle π k (ends e)) (scene G k u c π R (e::M)) X +
    fresh G.law (middle (turn π e) k (ends e)) (scene G k u c (turn π e) R (e::M)) X ≤
    fresh G.law (middle π k (ends e)) (fun Y => c * scene G k u c π (R ∪ ends e) M Y) X +
    fresh G.law (middle (turn π e) k (ends e))
      (fun Y => c * scene G k u c (turn π e) (R ∪ ends e) M Y) X := by
  have hx {A : Finset ι} (h : A ⊆ active π P k) : A ⊆ active (turn π e) P k := by
    rwa [turn_active he]
  rw [scene_first G hm he hs hr hd,scene_first G (hx hm) (hx he) hs (hx hr) hd,
    fresh_scale,fresh_scale,scene_next G hm he hs hr hd,scene_next G (hx hm) (hx he) hs (hx hr) hd,
    levy_turn G hm he hs (union_subset hr he) subset_union_right,
    frame_turn G he hr,deficit_flip]
  have h := mul_le_mul_of_nonneg_left (deficit_price G he hn R)
    (mul_nonneg (Real.exp_pos (levy G k u c π (R ∪ ends e) M X)).le (frame_nn G k u π e R X))
  unfold both cap at h
  linarith only [h]

end Bulk.Ribbon
