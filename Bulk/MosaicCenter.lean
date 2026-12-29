module

public import Bulk.MosaicCompare

/-! # Compare each cycle at a source with its fraction of designated wires in the cube -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

namespace Mosaic

def mass (G : Network ι V b m) (j : ℕ) (x : Point) := labels G (sites G j x)

def shareOf (D : Finset ι) (M : ℝ) (π : Perm ι) (i : ι) : ℝ :=
  (∑ t ∈ D, hit π i t) / M

lemma mass_card (G : Network ι V b m) (j : ℕ) (x : Point) :
    ((mass G j x).card:ℝ) = (sites G j x).card * (32*m:ℝ) := by
  rw [mass,labels_card (fun _ h => site_primary h)];push_cast;rfl

lemma mass_le (G : Network ι V b m) (j : ℕ) (x : Point) :
    ((mass G j x).card:ℝ) ≤ cap b m j := by
  rw [mass_card,cap,← cast_size b j x,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card
    (show sites G j x ⊆ _ from leaves_in _ _ _ _))) (by positivity)

variable {D : Finset ι} {M : ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma share_bounds (hd : (D.card:ℝ) ≤ M) (π : Perm ι) (i : ι) :
    0 ≤ shareOf D M π i ∧ shareOf D M π i ≤ 1 := by
  have h := (Nat.cast_nonneg _).trans hd
  exact ⟨div_nonneg (count_nn π D i) h,div_le_one_of_le₀ ((count_le π D i).trans hd) h⟩

def pick (π : Perm ι) (A : Finset ι) (i : ι) := mark (∃ t ∈ A, π.SameCycle t i)
def offset (D : Finset ι) (M : ℝ) (π : Perm ι) (A : Finset ι) :=
  (∑ t ∈ D, pick π A t) / M

omit [Fintype ι] [DecidableEq ι] in
lemma offset_bounds (hd : (D.card:ℝ) ≤ M) (π : Perm ι) (A : Finset ι) :
    0 ≤ offset D M π A ∧ offset D M π A ≤ 1 := by
  have h := (Nat.cast_nonneg _).trans hd
  have hu : ∑ t ∈ D, pick π A t ≤ (D.card:ℝ) :=
    (Finset.sum_le_sum fun _ _ => mark_le _).trans (by simp)
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => mark_nn _) h,div_le_one_of_le₀ (hu.trans hd) h⟩

def panel (hd : (D.card:ℝ) ≤ M) : Panel ι where
  pay π A i := (1 + pick π A i - offset D M π A)/2
  step π A i := by simp [pick,Perm.sameCycle_apply_right]
  nn π A i := by
    have hh : 0 ≤ pick π A i := mark_nn _
    linarith [(offset_bounds hd π A).2]
  le π A i := by
    have hh : pick π A i ≤ 1 := mark_le _
    linarith [(offset_bounds hd π A).1]

omit [DecidableEq ι] in
lemma global_le (hd : (D.card:ℝ) ≤ M) (hm : 0 < M) (π : Perm ι) :
    (panel hd).score π D ≤ M/2 := by
  let A := (panel hd).best π D
  have h : (∑ t ∈ D, pick π A t) = offset D M π A * M := (div_mul_cancel₀ _ hm.ne').symm
  change (∑ t ∈ D, (1 + pick π A t - offset D M π A)/2) ≤ M/2
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,h]
  nlinarith [(offset_bounds hd π A).2]
end Mosaic
end Bulk.Net
