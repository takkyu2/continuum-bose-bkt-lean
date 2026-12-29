module

public import Bulk.MosaicPanel

/-! # Compare a local optimal test with its share of the whole cube -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

namespace Panel

variable (U : Panel ι)

def value (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) :=
  avg G.weight fun π => U.score π (pool G (active π P) j x)

def quota (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :=
  avg G.weight fun π => U.rate π (pool G (active π P) j x) *
    (pane G (active π P) j x k y).card

lemma value_nn (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) :
    0 ≤ U.value G P j x := G.unit.nonneg fun _ => U.score_nn _ _

lemma quota_nn (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) (k : ℕ) (y : Point) :
    0 ≤ U.quota G P j x k y :=
  G.unit.nonneg fun _ => mul_nonneg (U.rate_nn _ _) (Nat.cast_nonneg _)

lemma compare_score (G : Network ι V b m) (hb : Wide b a) (he : 0 ≤ ε) (hk : k ≤ j)
    (hs : Scale b m a P.card k ε) (x y : Point) :
    avg G.weight (fun π => U.score π (pane G (active π P) j x k y)) ≤
      U.quota G P j x k y + sliceError j ε * cap b m k := by
  let t := fun π => pane G (active π P) j x k y
  refine (compare G hb he hk hs (U.test t) x y).trans (add_le_add ?_ le_rfl)
  refine G.unit.mono fun π => ?_
  let L := pane G (active π P) j x k y
  let H := pool G (active π P) j x
  change L.card / (H.card:ℝ) * (∑ i ∈ H, U.pay π (U.best π (t π)) i) ≤ U.rate π H * L.card
  exact (mul_le_mul_of_nonneg_left (U.ge π H _) (by positivity)).trans
    (le_of_eq (by unfold rate; ring))

lemma quota_sum (G : Network ι V b m) (P : Finset ι) (l k : ℕ) (x : Point) :
    (∑ y ∈ descend b l x, U.quota G P (l+k) x k y) = U.value G P (l+k) x := by
  rw [value,show (∑ y ∈ descend b l x, U.quota G P (l+k) x k y) = avg G.weight (fun π =>
    ∑ y ∈ descend b l x, U.rate π (pool G (active π P) (l+k) x) *
      (pane G (active π P) (l+k) x k y).card) from (avg_sum _ _ _).symm]
  simp only [← Finset.mul_sum,split_card,full_pane,rate_mul]


end Panel
end Bulk.Net
