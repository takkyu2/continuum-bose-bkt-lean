module

public import Bulk.NetChange
public import Bulk.NetTransfer

/-! # A quantitative step independent of the number of smaller boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {ε η : ℝ} {d l K : ℕ}

def charge (b m j d k : ℕ) (ε η q : ℝ) : ℝ :=
  (1 + cap b m d) * (boost j * η + sliceError j ε) + fine q d + fine q k

lemma small_quota (hr : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (he : 0 ≤ ε) (hk : k ≤ j) (hd : d ≤ k) (hs : Scale b m a T.card k ε) (h : P ⊆ T)
    (ht : coverage G T j x - coverage G P j x ≤ η * cap b m j) (y : Point) :
    quota G T j x k y ≤ quota G P j x k y +
      (cap b m d * (boost j * η + sliceError j ε) + fine q d + boost j * η) * cap b m k := by
  have hw := G.unit.mono (fun π => share_change G π hb.wide.size (active_mono π h) j x k y)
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
    value G T k y ≤ quota G P (l+k) x k y + charge b m (l+k) d k ε η q * cap b m k := by
  have h1 := transfer (hr _ Finset.subset_union_left) hb he hs Finset.subset_union_right hy hc
  have h2 := small_quota (hr _ (Finset.Subset.refl _)) hb he (by omega) hd hs
    Finset.subset_union_left ht y
  unfold charge
  linarith only [h1,h2]

end Bulk.Net
