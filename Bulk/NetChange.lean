module

public import Bulk.NetCoverage

/-! # A small increase in coverage controls both parts of the quota -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {ε η : ℝ} {d K : ℕ}

lemma share_change (G : Network ι V b m) (π : Perm ι) (hb : 24 ≤ b) (h : R ⊆ T)
    (j : ℕ) (x : Point) (k : ℕ) (y : Point) :
    share G π (pool G T j x) * (pane G T j x k y).card ≤
      share G π (pool G R j x) * (pane G R j x k y).card +
        ((pane G T j x k y).card - (pane G R j x k y).card:ℝ) +
        factor b m j k * ((pool G T j x).card - (pool G R j x).card:ℝ) := by
  have hh := pool_mono G h j x
  have hh' := pane_mono G h j x k y
  have hu : (0:ℝ) ≤ (pane G T j x k y).card - (pane G R j x k y).card :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card hh'))
  have hv : (0:ℝ) ≤ (pool G T j x).card - (pool G R j x).card :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card hh))
  have h1 := mul_le_mul_of_nonneg_right (share_le G π (pool G R j x)) hu
  have h2 := mul_le_mul_of_nonneg_right (share_gain G π hh)
    (Nat.cast_nonneg (pane G T j x k y).card)
  rw [show ((pool G T j x).card - (pool G R j x).card:ℝ) / (pool G T j x).card *
      (pane G T j x k y).card = (pane G T j x k y).card / ((pool G T j x).card:ℝ) *
      ((pool G T j x).card - (pool G R j x).card:ℝ) by ring] at h2
  linarith only [h1,h2.trans (mul_le_mul_of_nonneg_right (factor_bound _ _ hb _ _ _ _) hv)]

lemma small_fresh (G : Network ι V b m) (hb : Wide b a) (he : 0 ≤ ε) (hk : k ≤ j)
    (hs : Scale b m a T.card k ε) (h : P ⊆ T)
    (ht : coverage G T j x - coverage G P j x ≤ η * cap b m j) (y : Point) :
    avg G.weight (fun π => ∑ i ∈ pane G (active π T) j x k y, fresh P π i) ≤
      (boost j * η + sliceError j ε) * cap b m k := by
  rw [add_mul]
  refine (compare G hb he hk hs (fresh_test P) x y).trans (add_le_add ?_ le_rfl)
  have h1 (π : Perm ι) := mul_le_mul
    (factor_bound G (active π T) hb.size j x k y)
    (fresh_gain G π P _ (active_mono π h) j x)
    (Finset.sum_nonneg fun _ _ => mark_nn _) (factor_nn _ _ _ _)
  refine (G.unit.mono h1).trans ?_
  rw [avg_left,avg_sub,← factor_tiny G (by have := hb.size;omega)]
  exact mul_le_mul_of_nonneg_left ht (factor_nn _ _ _ _)

lemma small_pane (hr : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (he : 0 ≤ ε) (hk : k ≤ j) (hd : d ≤ k) (hs : Scale b m a T.card k ε) (h : P ⊆ T)
    (ht : coverage G T j x - coverage G P j x ≤ η * cap b m j) (y : Point) :
    avg G.weight (fun π => ((pane G (active π T) j x k y).card -
      (pane G (active π P) j x k y).card:ℝ)) ≤
      (cap b m d * (boost j * η + sliceError j ε) + fine q d) * cap b m k := by
  have hw := G.unit.mono (fun π => window_gain G (active π T) P π j x hd y)
  rw [avg_add,avg_add,avg_left G.weight (cap b m d)] at hw
  rw [avg_sub,add_mul,mul_assoc]
  linarith only [hw,hr.fail_sum hb d k y,mul_le_mul_of_nonneg_left
    (small_fresh G hb.wide he hk hs h ht y) (G.cap hb.bpos d).le]

end Bulk.Net
