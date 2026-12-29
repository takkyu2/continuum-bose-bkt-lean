module

public import Bulk.MosaicCenter

/-! # A simultaneous bound for the errors in the local mass of every cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

namespace Mosaic

def deficit (G : Network ι V b m) (j : ℕ) (x z : Point) (π : Perm ι) :=
  let U := panel (mass_le G j x)
  2 * U.localPay G z π (U.local_pick G z π).choose - 32*m

lemma local_err (G : Network ι V b m) (j : ℕ) (x z : Point) (π : Perm ι) (A : Finset ι) :
    (∑ l, pick π A (G.label z l)) - (32*m:ℝ) * offset (mass G j x) (cap b m j) π A ≤
      deficit G j x z π := by
  let U := panel (mass_le G j x)
  have h := (U.local_pick G z π).choose_spec A
  change (∑ l, (1 + pick π A (G.label z l) - offset (mass G j x) (cap b m j) π A)/2) ≤
    U.localPay G z π (U.local_pick G z π).choose at h
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ,slot_card] at h
  push_cast at h
  change _ ≤ 2 * U.localPay G z π (U.local_pick G z π).choose - 32*m
  linarith only [h]

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma pick_empty (π : Perm ι) (i : ι) : pick π ∅ i = 0 := by simp [pick]
omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma pick_singleton (π : Perm ι) (t i : ι) : pick π {t} i = hit π t i := by
  simp [pick,hit]

lemma deficit_nn (G : Network ι V b m) (j : ℕ) (x z : Point) (π : Perm ι) :
    0 ≤ deficit G j x z π := by simpa [offset] using local_err G j x z π ∅

lemma hit_err (G : Network ι V b m) (j : ℕ) (x z : Point) (π : Perm ι) (i : ι) :
    (∑ l, hit π i (G.label z l)) - (32*m:ℝ) * shareOf (mass G j x) (cap b m j) π i ≤
      deficit G j x z π := by simpa [offset,shareOf] using local_err G j x z π {i}

lemma deficit_sum (h : Refined b m ε) (G : Network ι V b m) (j : ℕ) (x : Point) :
    avg G.weight (fun π => ∑ z ∈ sites G j x, deficit G j x z π) ≤
      cap b m j - (sites G j x).card * (32*m) + 2*ε * cap b m j := by
  let U := panel (mass_le G j x)
  have h₁ := U.compare_all h G j x
  have hb : 0 < b := by obtain ⟨_,_,_,_,_,hb,_⟩ := h; exact hb.budget.bpos
  have h₂ : avg G.weight (fun π => U.score π (mass G j x)) ≤ cap b m j/2 :=
    G.unit.bound (global_le (mass_le G j x) (G.cap hb j))
  have he (z : Point) : avg G.weight (deficit G j x z) = 2*U.bill G z - 32*m := by
    change avg G.weight (fun π => 2 * U.localPay G z π (U.local_pick G z π).choose - 32*m) = _
    rw [avg_sub,avg_left,G.unit.const,Panel.bill]
  rw [avg_sum G.weight _ (deficit G j x)]
  simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  change 2 * U.total G j x - _ ≤ _
  unfold mass at h₂
  linarith only [h₁,h₂]

end Mosaic
end Bulk.Net
