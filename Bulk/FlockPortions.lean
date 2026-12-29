module

public import Bulk.FlockRank
public import Bulk.NetPlan

/-! # Averaging the r-th occupancy over a smaller window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Net Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ} {ε : ℝ}

variable (r : ℕ) [NeZero r]

lemma fraction_nn (G : Network ι V b m) (π : Perm ι) (T : Finset ι) : 0 ≤ fraction r G π T :=
  div_nonneg (prize_nn r _ _ _) (Nat.cast_nonneg _)

lemma fraction_le (G : Network ι V b m) (π : Perm ι) (T : Finset ι) : fraction r G π T ≤ 1 :=
  div_le_one_of_le₀ (prize_le r _ _ _) (Nat.cast_nonneg _)

lemma fraction_mul (G : Network ι V b m) (π : Perm ι) (T : Finset ι) :
    fraction r G π T * T.card = prize r G π T := by
  unfold fraction
  rcases (Nat.cast_nonneg T.card : (0:ℝ) ≤ _).eq_or_lt with e|e
  · linarith [prize_nn r G π T,prize_le r G π T,show prize r G π T / (T.card:ℝ) * T.card = 0 by rw [← e];ring]
  exact div_mul_cancel₀ _ e.ne'


lemma fraction_gain (G : Network ι V b m) (π : Perm ι) (h : R ⊆ T) :
    fraction r G π T - fraction r G π R ≤ ((T.card:ℝ) - R.card) / T.card := by
  have hs : (R.card:ℝ) ≤ T.card := Nat.cast_le.mpr (Finset.card_le_card h)
  rcases (Nat.cast_nonneg T.card : (0:ℝ) ≤ _).eq_or_lt with he|he
  · rw [← he,div_zero,fraction,← he,div_zero];linarith [fraction_nn r G π R]
  rw [le_div_iff₀ he,sub_mul,fraction_mul]
  have hl := mul_le_mul_of_nonneg_left hs (fraction_nn r G π R)
  rw [fraction_mul] at hl
  linarith [prize_gain r G π h]


def merit (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) :=
  avg G.weight fun π => prize r G π (pool G (active π P) j x)

def prorate (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :=
  avg G.weight fun π => fraction r G π (pool G (active π P) j x) *
    (pane G (active π P) j x k y).card

lemma merit_nn (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) :
    0 ≤ merit r G P j x := G.unit.nonneg fun _ => prize_nn r _ _ _

lemma prorate_nn (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :
    0 ≤ prorate r G P j x k y :=
  G.unit.nonneg fun _ => mul_nonneg (fraction_nn r _ _ _) (Nat.cast_nonneg _)


lemma prorate_sum (G : Network ι V b m) (P : Finset ι) (l k : ℕ) (x : Point) :
    (∑ y ∈ descend b l x, prorate r G P (l+k) x k y) = merit r G P (l+k) x := by
  rw [merit,show (∑ y ∈ descend b l x, prorate r G P (l+k) x k y) = avg G.weight (fun π =>
    ∑ y ∈ descend b l x, fraction r G π (pool G (active π P) (l+k) x) *
      (pane G (active π P) (l+k) x k y).card) from (avg_sum _ _ _).symm]
  simp only [← Finset.mul_sum,split_card,full_pane,fraction_mul]

end Bulk.Flock
