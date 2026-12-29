module

public import Bulk.FlockPortions

/-! # Use the best list from the source and the least occupied entry at the destination -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Net Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ} {ε : ℝ}

variable (r : ℕ) [NeZero r]

lemma compare_prize (G : Network ι V b m) (hb : Wide b a) (he : 0 ≤ ε) (hk : k ≤ j)
    (hs : Scale b m a P.card k ε) (x y : Point) :
    avg G.weight (fun π => prize r G π (pane G (active π P) j x k y)) ≤
      prorate r G P j x k y + sliceError j ε * cap b m k := by
  let U := fun π => pane G (active π P) j x k y
  let D := fun π => pool G (active π P) j x
  let I := fun π => best r G π (U π)
  let t := fun π => least π (D π) (I π)
  refine (G.unit.mono (fun π => score_le π (U π) (I π) (t π))).trans ?_
  refine (compare G hb he hk hs (ballot_test I t) x y).trans (add_le_add ?_ le_rfl)
  refine G.unit.mono fun π => ?_
  change (U π).card / ((D π).card:ℝ) * score π (D π) (I π) ≤
    fraction r G π (D π) * (U π).card
  exact (mul_le_mul_of_nonneg_left (prize_ge G π (D π) (I π)) (by positivity)).trans
    (le_of_eq (by unfold fraction;ring))

end Bulk.Flock
