module

public import Bulk.RibbonChain

/-! # Conditional weights of the two possible connections of four endpoints -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)

  {π : Perm ι} {k : ℕ} {A B P : Finset ι} {e : ι × ι}

lemma route_union (ha : A ⊆ active π P k) (hb : B ⊆ active π P k)
    (hs : Disjoint A B) (u : ℝ≥0) (X : ι → S) :
    route G π (clock u (A ∪ B)) (zone π k (A ∪ B)) X =
      route G π (clock u A) (zone π k A) X * route G π (clock u B) (zone π k B) X := by
  have he : zone π k (A ∪ B) = zone π k A ∪ zone π k B := union_biUnion
  rw [route,he,prod_union (zone_disjoint ha hb hs)]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have hn : i ∉ B := fun h => disjoint_left.mp (zone_disjoint ha hb hs) hi (sub_zone _ _ _ h)
    simp [clock,hn]
  refine prod_congr rfl fun i hi => ?_
  have hn : i ∉ A := fun h => disjoint_left.mp (zone_disjoint hb ha hs.symm) hi (sub_zone _ _ _ h)
  simp [clock,hn]

variable [Fintype ι]

def face (π : Perm ι) (k : ℕ) (A : Finset ι) (u : ℝ≥0) :=
  fresh G.law (middle π k A) (route G π (clock u A) (zone π k A))

lemma face_nice (π : Perm ι) (k : ℕ) (A : Finset ι) (u : ℝ≥0) :
    Nice (face G π k A u) := fresh_nice _ _ (nice_route _ _ _ _)

lemma face_nn (π : Perm ι) (k : ℕ) (A : Finset ι) (u : ℝ≥0) (X : ι → S) :
    0 ≤ face G π k A u X := fresh_nn _ _ (route_nn _ _ _ _) _

lemma face_union (ha : A ⊆ active π P k) (hb : B ⊆ active π P k)
    (hs : Disjoint A B) (u : ℝ≥0) (X : ι → S) :
    face G π k (A ∪ B) u X = face G π k A u X * face G π k B u X := by
  unfold face
  rw [middle_union,funext (route_union G ha hb hs u)]
  exact fresh_prod _ (nice_route _ _ _ _) (nice_route _ _ _ _)
    (route_away G (zone_disjoint ha hb hs) _) (route_away G (zone_disjoint hb ha hs.symm) _) X

lemma face_single {i : ι} (h : i ∈ active π P k) (u : ℝ≥0) (X : ι → S) :
    face G π k {i} u X = G.link (u+k) (X i) (X (step π i (k+1))) := by
  simpa [face,middle,zone] using fresh_arm G h u X

lemma face_pair (h : ends e ⊆ active π P k) (hne : e.1 ≠ e.2) (u : ℝ≥0) (X : ι → S) :
    face G π k (ends e) u X =
      G.link (u+k) (X e.1) (X (step π e.1 (k+1))) *
      G.link (u+k) (X e.2) (X (step π e.2 (k+1))) := by
  obtain ⟨hi,hj⟩ := ends_sub.mp h
  rw [show ends e = {e.1} ∪ {e.2} by simp [ends],
    face_union G (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj) (by simp [hne]),
    face_single G hi,face_single G hj]

structure Near (k : ℕ) (u : ℝ≥0) (c : ℝ) (x y : S) : Prop where
  one : ∀ z, G.link k x z ≤ c * G.link (u+k) x z
  both : ∀ z w, G.link k x z * G.link k y w ≤
    c * (G.link (u+k) x z * G.link (u+k) y w)
  cross : ∀ z w, G.link k x z * G.link k y w ≤
    c * (G.link (u+k) x w * G.link (u+k) y z)

lemma compare_face {u : ℝ≥0} {c : ℝ} {X : ι → S} (h : ends e ⊆ active π P k)
    (hs : Near G k u c (X e.1) (X e.2)) :
    2 * face G π k (ends e) 0 X ≤
      c * (face G π k (ends e) u X + face G (turn π e) k (ends e) u X) := by
  obtain ⟨hi,hj⟩ := ends_sub.mp h
  by_cases hn : e.1 = e.2
  · rw [show ends e = {e.1} by simp [ends,hn],show turn π e = π by rw [turn,hn,show swap e.2 e.2 = (1 : Perm ι) from swap_self _,mul_one],
      face_single G hi,face_single G hi,zero_add]
    linarith [hs.one (X (step π e.1 (k+1)))]
  have h' : ends e ⊆ active (turn π e) P k := by rwa [turn_active h]
  have hf (x : ι) (hx : swap e.1 e.2 x ∈ active π P k) :
      step (turn π e) x (k+1) = step π (swap e.1 e.2 x) (k+1) :=
    flip_step (active_sub _ _ _ hi) (active_sub _ _ _ hj) hx (by omega) le_rfl
  rw [face_pair G h hn,face_pair G h hn,face_pair G h' hn,zero_add,
    hf e.1 (by simpa using hj),hf e.2 (by simpa using hi),swap_apply_left,swap_apply_right,
    two_mul,mul_add]
  exact add_le_add (hs.both _ _) (hs.cross _ _)

end Bulk.Ribbon
