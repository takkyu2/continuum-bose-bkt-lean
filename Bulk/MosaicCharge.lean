module

public import Bulk.MosaicTransfer

/-! # The price of increasing the set of marked cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

namespace Panel

variable (U : Panel ι)

lemma rate_change (G : Network ι V b m) (π : Perm ι) (hb : 24 ≤ b) (h : R ⊆ T)
    (j : ℕ) (x : Point) (k : ℕ) (y : Point) :
    U.rate π (pool G T j x) * (pane G T j x k y).card ≤
      U.rate π (pool G R j x) * (pane G R j x k y).card +
        ((pane G T j x k y).card - (pane G R j x k y).card:ℝ) +
        factor b m j k * ((pool G T j x).card - (pool G R j x).card:ℝ) := by
  have hh := pool_mono G h j x
  have hh' := pane_mono G h j x k y
  have hu : (0:ℝ) ≤ (pane G T j x k y).card - (pane G R j x k y).card :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card hh'))
  have hv : (0:ℝ) ≤ (pool G T j x).card - (pool G R j x).card :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card hh))
  have h1 := mul_le_mul_of_nonneg_right (U.rate_le π (pool G R j x)) hu
  have h2 := mul_le_mul_of_nonneg_right (U.rate_gain π hh)
    (Nat.cast_nonneg (pane G T j x k y).card)
  rw [show ((pool G T j x).card - (pool G R j x).card:ℝ) / (pool G T j x).card *
      (pane G T j x k y).card = (pane G T j x k y).card / ((pool G T j x).card:ℝ) *
      ((pool G T j x).card - (pool G R j x).card:ℝ) by ring] at h2
  linarith only [h1,h2.trans (mul_le_mul_of_nonneg_right (factor_bound _ _ hb _ _ _ _) hv)]

lemma small_quota (hr : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (he : 0 ≤ ε) (hk : k ≤ j) (hd : d ≤ k) (hs : Scale b m a T.card k ε) (h : P ⊆ T)
    (ht : coverage G T j x - coverage G P j x ≤ η * cap b m j) (y : Point) :
    U.quota G T j x k y ≤ U.quota G P j x k y +
      (cap b m d * (boost j * η + sliceError j ε) + fine q d + boost j * η) * cap b m k := by
  have hw := G.unit.mono (fun π => U.rate_change G π hb.wide.size (active_mono π h) j x k y)
  rw [avg_add,avg_add,avg_left,avg_sub G.weight (fun π => ((pool G (active π T) j x).card:ℝ))] at hw
  have hl := mul_le_mul_of_nonneg_left ht (factor_nn b m j k)
  rw [factor_tiny G hb.bpos] at hl
  unfold quota
  rw [add_mul _ (boost j * η),← add_assoc]
  exact hw.trans (add_le_add (add_le_add le_rfl (small_pane hr hb he hk hd hs h ht y)) hl)

lemma charge_bound (hb : Budget b m a p q K)
    (hr : ∀ E, P ⊆ E → Rare G (sites G (l+k) x) p E)
    (he : 0 ≤ ε) (hd : d ≤ k) (hs : Scale b m a (P ∪ T).card k ε)
    (ht : coverage G (P ∪ T) (l+k) x - coverage G P (l+k) x ≤ η * cap b m (l+k))
    (hy : y ∈ descend b l x) (hc : sites G k y ⊆ sites G (l+k) x) :
    U.value G T k y ≤ U.quota G P (l+k) x k y + charge b m (l+k) d k ε η q * cap b m k := by
  have h1 := U.transfer (hr _ Finset.subset_union_left) hb he hs Finset.subset_union_right hy hc
  have h2 := U.small_quota (hr _ (Finset.Subset.refl _)) hb he (by omega) hd hs
    Finset.subset_union_left ht y
  unfold charge
  linarith only [h1,h2]


end Panel
end Bulk.Net
