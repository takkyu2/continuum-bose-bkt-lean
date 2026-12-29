module

public import Bulk.NetGain

/-! # Measuring additional coverage and controlling the fraction in a largest cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


def coverage (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) :=
  avg G.weight fun π => ((pool G (active π P) j x).card:ℝ)

def factor (b m j k : ℕ) := boost j * cap b m k / cap b m j

lemma coverage_bounds (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) :
    0 ≤ coverage G P j x ∧ coverage G P j x ≤ cap b m j :=
  ⟨G.unit.nonneg fun _ => Nat.cast_nonneg _,
    (G.unit.mono fun _ => pool_card _ _ _ _).trans (G.unit.const _).le⟩

lemma factor_nn (b m j k : ℕ) : 0 ≤ factor b m j k := by
  unfold factor boost cap vol
  positivity

lemma factor_bound (G : Network ι V b m) (R : Finset ι) (hb : 24 ≤ b)
    (j : ℕ) (x : Point) (k : ℕ) (y : Point) :
    (pane G R j x k y).card / ((pool G R j x).card:ℝ) ≤ factor b m j k := by
  rcases (pool G R j x).eq_empty_or_nonempty with h|h
  · rw [h,Finset.card_empty,Nat.cast_zero,div_zero]; exact factor_nn _ _ _ _
  rw [factor,div_le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr h))
    (G.cap (by omega) _)]
  refine (mul_le_mul (pane_card G R j x k y) (pool_lower hb (pool_nonempty h))
    (G.cap (by omega) _).le (G.cap (by omega) _).le).trans (le_of_eq (by ring))

lemma factor_tiny (G : Network ι V b m) (hb : 0 < b) (j k : ℕ) (η : ℝ) :
    factor b m j k * (η * cap b m j) = boost j * η * cap b m k := by
  unfold factor
  have h := G.cap hb j
  field_simp

lemma fresh_gain (G : Network ι V b m) (π : Perm ι) (P T : Finset ι)
    (h : active π P ⊆ T) (j : ℕ) (x : Point) :
    ∑ i ∈ pool G T j x, fresh P π i ≤
      ((pool G T j x).card:ℝ) - (pool G (active π P) j x).card := by
  let S := pool G (active π P) j x
  let U := pool G T j x
  have hs : S ⊆ U := pool_mono G h j x
  have he : (∑ i ∈ S, fresh P π i) = 0 :=
    Finset.sum_eq_zero fun _ hi => mark_false (not_not.mpr (Finset.mem_inter.mp hi).2)
  have hf : ∑ i ∈ U, fresh P π i = ∑ i ∈ U \ S, fresh P π i := by
    rw [← Finset.sum_sdiff hs,he,add_zero]
  change (∑ i ∈ U, fresh P π i) ≤ (U.card:ℝ) - S.card
  rw [hf]
  refine (Finset.sum_le_sum (fun _ _ => mark_le _)).trans ?_
  rw [Finset.sum_const,Finset.card_sdiff_of_subset hs,nsmul_eq_mul,
    Nat.cast_sub (Finset.card_le_card hs),mul_one]

lemma share_gain (G : Network ι V b m) (π : Perm ι) (h : R ⊆ T) :
    share G π T - share G π R ≤ ((T.card:ℝ) - R.card) / T.card := by
  have hs : (R.card:ℝ) ≤ T.card := Nat.cast_le.mpr (Finset.card_le_card h)
  rcases (Nat.cast_nonneg T.card : (0:ℝ) ≤ _).eq_or_lt with he|he
  · rw [← he,div_zero,share,← he,div_zero];linarith [share_nn G π R]
  rw [le_div_iff₀ he,sub_mul,share_mul]
  have hl := mul_le_mul_of_nonneg_left hs (share_nn G π R)
  rw [share_mul] at hl
  linarith [peak_gain G π h]

end Bulk.Net
