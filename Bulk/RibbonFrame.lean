module

public import Bulk.RibbonPaid

/-! # Factors outside an exchange are unchanged when the two continuations are switched -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  [Fintype ι] {π : Perm ι} {k : ℕ} {A B P R T : Finset ι} {e a : ι × ι}
  {u : ℝ≥0} {c : ℝ} {X : ι → S}

/-- Interactions in earlier blocks R have been removed and their outgoing times extended. -/
def density (k : ℕ) (u : ℝ≥0) (π : Perm ι) (R : Finset ι) (X : ι → S) :=
  route G π (clock u R) univ X * Real.exp (-energy G.E (middle π k R) X)

def frame (k : ℕ) (u : ℝ≥0) (π : Perm ι) (e : ι × ι) (R : Finset ι) (X : ι → S) :=
  route G π (clock u R) (zone π k (ends e))ᶜ X *
    Real.exp (-energy G.E (middle π k (R ∪ ends e)) X)

lemma density_nice (k : ℕ) (u : ℝ≥0) (π : Perm ι) (R : Finset ι) :
    Nice (density G k u π R) :=
  (nice_route _ _ _ _).mul (nice_energy G.nonneg G.measurable _)

lemma density_nn (k : ℕ) (u : ℝ≥0) (π : Perm ι) (R : Finset ι) (X : ι → S) :
    0 ≤ density G k u π R X :=
  mul_nonneg (route_nn _ _ _ _ _) (Real.exp_pos _).le

lemma frame_nn (k : ℕ) (u : ℝ≥0) (π : Perm ι) (e : ι × ι) (R : Finset ι) (X : ι → S) :
    0 ≤ frame G k u π e R X :=
  mul_nonneg (route_nn _ _ _ _ _) (Real.exp_pos _).le

lemma frame_turn (he : ends e ⊆ active π P k) (hr : R ⊆ active π P k) (u : ℝ≥0) :
    frame G k u (turn π e) e R = frame G k u π e R := by
  funext X
  rw [frame,frame,zone_turn he he (.inl (Subset.refl _)),
    middle_turn he (union_subset hr he) (.inl subset_union_right)]
  congr 1
  exact route_congr G rfl fun i hi =>
    ⟨turn_fix (fun h => mem_compl.mp hi (sub_zone _ _ _ h)),rfl,rfl,rfl⟩

lemma frame_away (k : ℕ) (u : ℝ≥0) (π : Perm ι) (e : ι × ι) (R : Finset ι) :
    away (middle π k (ends e)) (frame G k u π e R) := by
  unfold frame
  apply (route_away G disjoint_compl_left _).mul
  exact fun X Y => congrArg (fun x => Real.exp (-x))
    ((energy_away G.E (middle π k (R ∪ ends e))).mono
      (middle_sub π k subset_union_right) X Y)

lemma density_split (he : ends e ⊆ active π P k) (hr : R ⊆ active π P k)
    (hd : Disjoint (ends e) R) (u : ℝ≥0) (X : ι → S) :
    density G k u π R X = frame G k u π e R X *
      (route G π (clock 0 (ends e)) (zone π k (ends e)) X *
      Real.exp (-toll G.E (middle π k (ends e)) (middle π k R) X)) := by
  have ht : route G π (clock u R) (zone π k (ends e)) X =
      route G π (clock 0 (ends e)) (zone π k (ends e)) X := by
    refine route_congr G rfl fun i hi => ⟨rfl,?_,rfl,rfl⟩
    simp [clock_zone he hr hd u i hi,show clock 0 (ends e) i = 0 by simp [clock]]
  rw [density,frame,toll,middle_union,mul_mul_mul_comm,← Real.exp_add,
    show ∀ x y : ℝ, -y + -(x-y) = -x by intros; ring,← ht]
  congr 1
  rw [mul_comm]
  exact (prod_mul_prod_compl _ _).symm

lemma density_wide (he : ends e ⊆ active π P k) (hr : R ⊆ active π P k)
    (hd : Disjoint (ends e) R) (u : ℝ≥0) (X : ι → S) :
    density G k u π (R ∪ ends e) X = frame G k u π e R X *
      route G π (clock u (ends e)) (zone π k (ends e)) X := by
  let D := zone π k (ends e)
  have ht : route G π (clock u (R ∪ ends e)) D X = route G π (clock u (ends e)) D X := by
    refine route_congr G rfl fun i hi => ⟨rfl,?_,rfl,rfl⟩
    have h : i ∉ R := fun h => disjoint_left.mp (zone_disjoint he hr hd) hi (sub_zone _ _ _ h)
    simp [clock,h]
  have hf : route G π (clock u (R ∪ ends e)) Dᶜ X = route G π (clock u R) Dᶜ X := by
    refine route_congr G rfl fun i hi => ⟨rfl,?_,rfl,rfl⟩
    have h : i ∉ ends e := fun h => mem_compl.mp hi (sub_zone _ _ _ h)
    simp [clock,h]
  rw [density,frame,mul_comm (_ * Real.exp _) _,← mul_assoc,← ht,← hf]
  congr 1
  exact (prod_mul_prod_compl _ _).symm

lemma fresh_pay (he : ends e ⊆ active π P k) (hr : R ⊆ active π P k)
    (hd : Disjoint (ends e) R) (u : ℝ≥0) (X : ι → S) :
    fresh G.law (middle π k (ends e)) (density G k u π R) X =
      frame G k u π e R X * paid G π k (ends e) R X := by
  rw [funext (density_split G he hr hd u),fresh_right G.law (frame_away G _ _ _ _ _)]
  rfl

lemma fresh_wide (he : ends e ⊆ active π P k) (hr : R ⊆ active π P k)
    (hd : Disjoint (ends e) R) (u : ℝ≥0) (X : ι → S) :
    fresh G.law (middle π k (ends e)) (density G k u π (R ∪ ends e)) X =
      frame G k u π e R X * face G π k (ends e) u X := by
  rw [funext (density_wide G he hr hd u),fresh_right G.law (frame_away G _ _ _ _ _)]
  rfl

end Bulk.Ribbon
