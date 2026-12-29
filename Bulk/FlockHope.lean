module

public import Bulk.FlockFloor

/-! # Adding the contributions of full sites in one window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Net Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ} {ε : ℝ}

variable (r : ℕ) [NeZero r]
variable {d : ℕ} {η : ℝ}

lemma base_est (h : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (hr : r ≤ m) (he : 0 ≤ ε) (hs : Scale b m a P.card 0 ε)
    (hq : p + 2*q + sliceError j ε ≤ seed r) (hz : y ∈ sites G j x) :
    (32*m:ℝ)*seed r ≤ prorate r G P j x 0 y := by
  have h1 := (local_floor r h hb hr hz).trans (compare_prize r G hb.wide he (Nat.zero_le j) hs x y)
  rw [cap_zero] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg m : (0:ℝ) ≤ _)]

def hope (G : Network ι V b m) (j : ℕ) (x : Point) :=
  (sites G j x).card * ((32*m:ℝ)*seed r)

lemma base_rank (h : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (hr : r ≤ m) (he : 0 ≤ ε) (hs : Scale b m a P.card 0 ε)
    (hq : p + 2*q + sliceError j ε ≤ seed r) :
    hope r G j x ≤ merit r G P j x := by
  unfold hope
  have heq := prorate_sum r G P j 0 x
  rw [Nat.add_zero] at heq
  rw [← nsmul_eq_mul,← Finset.sum_const,← heq]
  exact (Finset.sum_le_sum (fun _ hz => base_est r h hb hr he hs hq hz)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (leaves_in _ _ _ _) (fun _ _ _ => prorate_nn r _ _ _ _ _ _))

end Bulk.Flock
