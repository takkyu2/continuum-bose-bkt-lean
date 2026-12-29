module

public import Bulk.RibbonDeficit
public import Bulk.RibbonTally

/-! # Ordered deficits are insensitive to the earlier exchanges -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  [Fintype ι] {π : Perm ι} {k : ℕ} {A B P R T : Finset ι} {e a : ι × ι}
  {u : ℝ≥0} {c : ℝ} {X : ι → S}
  {M : List (ι × ι)}

def levy (k : ℕ) (u : ℝ≥0) (c : ℝ) (π : Perm ι) (R : Finset ι) (M : List (ι × ι))
    (X : ι → S) := tally (fun e B => deficit G k u c π e B X) R M

@[simp] lemma levy_nil (k : ℕ) (u : ℝ≥0) (c : ℝ) (π : Perm ι) (R : Finset ι) (X : ι → S) :
    levy G k u c π R [] X = 0 := rfl

lemma levy_cons (k : ℕ) (u : ℝ≥0) (c : ℝ) (π : Perm ι) (R : Finset ι)
    (a : ι × ι) (M : List (ι × ι)) (X : ι → S) :
    levy G k u c π R (a::M) X = deficit G k u c π a R X +
      levy G k u c π (R ∪ ends a) M X := rfl

lemma levy_nice (hc : 0 ≤ c) (k : ℕ) (u : ℝ≥0) (π : Perm ι) (R : Finset ι) (M : List (ι × ι)) :
    Nice (levy G k u c π R M) := by
  induction M generalizing R with
  | nil => exact Nice.const 0
  | cons a M ih => exact (deficit_nice G hc k u π a R).add (ih _)

lemma deficit_static (ha : ends a ⊆ active π P k) (he : ends e ⊆ active π P k)
    (hs : Disjoint (ends e) (ends a)) (h : ends e ⊆ R) (u : ℝ≥0) (c : ℝ) :
    away (middle π k (ends e)) (deficit G k u c π a R) := by
  have hx {D : Finset ι} (hh : D ⊆ active π P k) : D ⊆ active (turn π a) P k := by
    rwa [turn_active ha]
  have hw := paid_away G (hx ha) (hx he) hs.symm h
  have hf := face_away G (hx ha) (hx he) hs.symm u
  rw [middle_turn ha he (.inr hs.symm)] at hw hf
  intro X Y
  simp only [deficit,both,cap,hw X Y,hf X Y,
    paid_away G ha he hs.symm h X Y,face_away G ha he hs.symm u X Y]

lemma deficit_turn (ha : ends a ⊆ active π P k) (he : ends e ⊆ active π P k)
    (hs : Disjoint (ends e) (ends a)) (hr : R ⊆ active π P k)
    (h : ends e ⊆ R) (u : ℝ≥0) (c : ℝ) :
    deficit G k u c (turn π e) a R = deficit G k u c π a R := by
  have hx {D : Finset ι} (hh : D ⊆ active π P k) : D ⊆ active (turn π a) P k := by
    rwa [turn_active ha]
  funext X
  simp only [deficit,both,cap,turn_comm π hs,paid_turn G he ha hs hr h,
    face_turn G he ha hs,paid_turn G (hx he) (hx ha) hs (hx hr) h,face_turn G (hx he) (hx ha) hs]

lemma levy_static (hm : used M ⊆ active π P k) (he : ends e ⊆ active π P k)
    (hs : Disjoint (ends e) (used M)) (h : ends e ⊆ R) (u : ℝ≥0) (c : ℝ) :
    away (middle π k (ends e)) (levy G k u c π R M) := by
  induction M generalizing R with
  | nil =>
    intro X Y
    rw [levy_nil,levy_nil]
  | cons a M ih =>
    rw [used_cons,union_subset_iff] at hm
    rw [used_cons,disjoint_union_right] at hs
    intro X Y
    -- Use the recurrence on both sides before comparing the reset configurations.
    rw [levy_cons,levy_cons,deficit_static G hm.1 he hs.1 h u c X Y,
      ih hm.2 hs.2 (R:=R ∪ ends a) (h.trans subset_union_left) X Y]

lemma levy_turn (hm : used M ⊆ active π P k) (he : ends e ⊆ active π P k)
    (hs : Disjoint (ends e) (used M)) (hr : R ⊆ active π P k) (h : ends e ⊆ R)
    (u : ℝ≥0) (c : ℝ) :
    levy G k u c (turn π e) R M = levy G k u c π R M := by
  induction M generalizing R with
  | nil =>
    funext X
    rw [levy_nil,levy_nil]
  | cons a M ih =>
    rw [used_cons,union_subset_iff] at hm
    rw [used_cons,disjoint_union_right] at hs
    funext X
    rw [levy_cons,levy_cons,deficit_turn G hm.1 he hs.1 hr h,
      ih hm.2 hs.2 (union_subset hr hm.1) (h.trans subset_union_left)]

lemma levy_le (hc : 0 ≤ c) (hm : used M ⊆ active π P k)
    (hp : M.Pairwise separate) (hn : ∀ a ∈ M, Near G k u c (X a.1) (X a.2)) :
    (M.map (fun e => deficit G k u c π e ∅ X)).sum ≤
    levy G k u c π ∅ M X + levy G k u c π ∅ M.reverse X := by
  refine tally_split (fun e B => deficit G k u c π e B X) hp (by simp) (by simp) (by simp) ?_
  intro a ha U V hu hv hd he hs
  rw [empty_union] at hu hv
  have h : ends a ⊆ active π P k := fun _ hi => hm (used_mem.mpr ⟨a,ha,hi⟩)
  exact deficit_split G h (hn _ ha) hc (hu.trans hm) (hv.trans hm) hd he hs

end Bulk.Ribbon
