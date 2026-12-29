module

public import Bulk.MosaicBill
public import Bulk.MosaicCharge

/-! # Comparison of the sum over all sites at the initial scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

namespace Panel

variable (U : Panel ι)

def total (G : Network ι V b m) (j : ℕ) (x : Point) :=
  ∑ z ∈ sites G j x, U.bill G z

lemma total_split (G : Network ι V b m) (l k : ℕ) (x : Point) :
    (∑ y ∈ descend b l x,
      ∑ z ∈ sites G (l+k) x ∩ descend b k y, U.bill G z) = U.total G (l+k) x := by
  let S := sites G (l+k) x
  have he (W : Finset Point) : (∑ z ∈ S ∩ W, U.bill G z) =
      ∑ z ∈ W, (if z ∈ S then U.bill G z else 0) := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_comm]
  change (∑ y ∈ descend b l x, ∑ z ∈ S ∩ descend b k y, U.bill G z) = ∑ z ∈ S, U.bill G z
  simp_rw [he]
  rw [← sum_split,← he,Finset.inter_eq_left.mpr (show S ⊆ _ from leaves_in _ _ _ _)]

lemma total_le (G : Network ι V b m) (P : Finset ι) {e : ℝ}
    (h : ∀ y ∈ descend b l x, (∑ z ∈ sites G (l+k) x ∩ descend b k y, U.bill G z) ≤
      U.quota G P (l+k) x k y + e * cap b m k) :
    U.total G (l+k) x ≤ U.value G P (l+k) x + e * cap b m (l+k) := by
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,total_split,quota_sum,Finset.sum_const,nsmul_eq_mul,cast_size] at ht
  rw [cap_add,mul_left_comm e]
  exact ht

def Proved (G : Network ι V b m) (j : ℕ) (x : Point) (F : ℕ) (e : ℝ) :=
  ∃ P : Finset ι, P.card ≤ F ∧ U.total G j x ≤ U.value G P j x + e * cap b m j

lemma initial (G : Network ι V b m) (hb : Budget b m a p q K) (x : Point) {F : ℕ} {e : ℝ}
    (hn : K * 2^j ≤ F) (he : 0 ≤ e) (hε : 0 ≤ ε)
    (hs : Scale b m a (K * 2^j) 0 ε) (hq : p + 2*q + sliceError j ε ≤ e) :
    U.Proved G j x F e := by
  obtain ⟨B,hB,h⟩ := hb.reserve G j x
  have hr := h B (Finset.Subset.refl _)
  have h1 : (∑ z ∈ descend b j x, if z ∈ sites G j x then U.bill G z else 0) = U.total G j x := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (show sites G j x ⊆ _ from leaves_in _ _ _ _)]
    rfl
  refine ⟨B,hB.trans hn,?_⟩
  have hl (z : Point) :
      (if z ∈ sites G j x then U.bill G z else 0) ≤ U.quota G B j x 0 z + e * (32*m) := by
    split
    next hz =>
      have hh := U.local_bill hr hb hz
      have hc := U.compare_score G hb.wide hε (Nat.zero_le j) (smaller hb.wide hB hs) x z
      rw [cap_zero] at hc
      linarith only [hh,hc,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg m)]
    exact add_nonneg (U.quota_nn _ _ _ _ _ _) (by positivity)
  have ht := Finset.sum_le_sum fun z (_ : z ∈ descend b j x) => hl z
  have hg := U.quota_sum G B j 0 x
  rw [Nat.add_zero] at hg
  rw [h1,Finset.sum_add_distrib,hg,Finset.sum_const,nsmul_eq_mul,cast_size] at ht
  exact ht.trans (le_of_eq (by unfold cap;ring))


end Panel
end Bulk.Net
