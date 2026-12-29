module

public import Bulk.RibbonPaid
public import Bulk.RibbonCharge

/-! # Deficit charged to a pair after removing earlier interactions -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  [Fintype ι] {π : Perm ι} {k : ℕ} {A B P R T : Finset ι} {e a : ι × ι}
  {u : ℝ≥0} {c : ℝ} {X : ι → S}

def cap (k : ℕ) (u : ℝ≥0) (c : ℝ) (π : Perm ι) (e : ι × ι) (X : ι → S) :=
  c * (face G π k (ends e) u X + face G (turn π e) k (ends e) u X)

def both (k : ℕ) (π : Perm ι) (e : ι × ι) (R : Finset ι) (X : ι → S) :=
  paid G π k (ends e) R X + paid G (turn π e) k (ends e) R X

def deficit (k : ℕ) (u : ℝ≥0) (c : ℝ) (π : Perm ι) (e : ι × ι) (R : Finset ι) (X : ι → S) :=
  loss (both G k π e R X) (cap G k u c π e X)

lemma cap_nn (hc : 0 ≤ c) (k : ℕ) (u : ℝ≥0) (π : Perm ι) (e : ι × ι) (X : ι → S) :
    0 ≤ cap G k u c π e X :=
  mul_nonneg hc (add_nonneg (face_nn _ _ _ _ _ _) (face_nn _ _ _ _ _ _))

lemma both_nn (k : ℕ) (π : Perm ι) (e : ι × ι) (R : Finset ι) (X : ι → S) :
    0 ≤ both G k π e R X :=
  add_nonneg (paid_nn _ _ _ _ _ _) (paid_nn _ _ _ _ _ _)

lemma deficit_nice (hc : 0 ≤ c) (k : ℕ) (u : ℝ≥0) (π : Perm ι) (e : ι × ι) (R : Finset ι) :
    Nice (deficit G k u c π e R) := by
  have hb : Nice (both G k π e R) := (paid_nice _ _ _ _ _).add (paid_nice _ _ _ _ _)
  have hd : Nice (cap G k u c π e) :=
    (Nice.const c).mul ((face_nice _ _ _ _ _).add (face_nice _ _ _ _ _))
  have hh (X) := loss_unit (both_nn G k π e R X) (cap_nn G hc k u π e X)
  exact Nice.of_nn ((measurable_const.sub (hb.meas.div hd.meas)).max measurable_const)
    (fun X => (hh X).1) (C:=1) (fun X => (hh X).2)

lemma cap_flip (k : ℕ) (u : ℝ≥0) (c : ℝ) (π : Perm ι) (e : ι × ι) :
    cap G k u c (turn π e) e = cap G k u c π e := by
  funext X; simp [cap,add_comm]

lemma deficit_flip (k : ℕ) (u : ℝ≥0) (c : ℝ) (π : Perm ι) (e : ι × ι) (R : Finset ι) :
    deficit G k u c (turn π e) e R = deficit G k u c π e R := by
  funext X; simp only [deficit,both,turn_twice,cap_flip G,add_comm]

lemma deficit_away (he : ends e ⊆ active π P k) (u : ℝ≥0) (c : ℝ) (R : Finset ι) :
    away (middle π k (ends e)) (deficit G k u c π e R) := by
  intro X Y
  have hf := middle_turn he he (.inl (Subset.refl _))
  simp only [deficit,both,cap,paid,face,hf,fresh_away _ _ _ X Y]

lemma face_cap (he : ends e ⊆ active π P k) (hn : Near G k u c (X e.1) (X e.2)) :
    face G π k (ends e) 0 X + face G (turn π e) k (ends e) 0 X ≤ cap G k u c π e X := by
  have h' : ends e ⊆ active (turn π e) P k := by rwa [turn_active he]
  have h₁ := compare_face G he hn
  have h₂ := compare_face G h' hn
  rw [turn_twice] at h₂
  unfold cap
  linarith

lemma deficit_price (he : ends e ⊆ active π P k) (hn : Near G k u c (X e.1) (X e.2))
    (R : Finset ι) :
    Real.exp (deficit G k u c π e R X) * both G k π e R X ≤ cap G k u c π e X :=
  loss_charge (both_nn _ _ _ _ _ _) ((add_le_add (paid_le _ _ _ _ _ _)
    (paid_le _ _ _ _ _ _)).trans (face_cap G he hn))

lemma deficit_split (he : ends e ⊆ active π P k) (hn : Near G k u c (X e.1) (X e.2))
    (hc : 0 ≤ c) (hr : R ⊆ active π P k) (ht : T ⊆ active π P k)
    (hd : Disjoint (ends e) R) (hf : Disjoint (ends e) T) (hu : Disjoint R T) :
    deficit G k u c π e ∅ X ≤ deficit G k u c π e R X + deficit G k u c π e T X := by
  have hh {A : Finset ι} (h : A ⊆ active π P k) : A ⊆ active (turn π e) P k := by
    rwa [turn_active he]
  apply loss_split (cap_nn _ hc _ _ _ _ _)
  unfold both
  linarith [paid_split G he hr ht hd hf hu X,paid_split G (hh he) (hh hr) (hh ht) hd hf hu X,
    face_cap G he hn]

lemma exchange_bound (he : ends e ⊆ active π P k) (hn : Near G k u c (X e.1) (X e.2))
    {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    (p-q)*paid G π k (ends e) ∅ X + (q-p)*paid G (turn π e) k (ends e) ∅ X ≤
      2 * deficit G k u c π e ∅ X * both G k π e ∅ X := by
  have h' : ends e ⊆ active (turn π e) P k := by rwa [turn_active he]
  have h₂ : 2 * face G (turn π e) k (ends e) 0 X ≤ cap G k u c π e X := by
    rw [← cap_flip G k u c π e]
    exact compare_face G h' hn
  exact orientation (paid_nn _ _ _ _ _ _) (paid_nn _ _ _ _ _ _)
    ((mul_le_mul_of_nonneg_left (paid_le _ _ _ _ _ _) (by norm_num)).trans (compare_face G he hn))
    ((mul_le_mul_of_nonneg_left (paid_le _ _ _ _ _ _) (by norm_num)).trans h₂) hp hq

end Bulk.Ribbon
