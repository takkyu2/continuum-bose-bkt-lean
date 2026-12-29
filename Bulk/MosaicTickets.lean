module

public import Bulk.MosaicLevy

/-! # Testing all transitions paid for by one sparse marking -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net.Mosaic
open Bulk.Block Bulk.Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

structure Tickets (G : Network ι V b m) (j : ℕ) (x : Point)
    (R : Finset ι) (X : ι → Point) (K : ℝ) (u : Perm ι → ι → ℝ) : Prop where
  nn : ∀ π i, 0 ≤ u π i
  le : ∀ π i, u π i ≤ 1
  outside : ∀ i ∉ R, ∀ π, u π i = 0
  cover : ∀ i ∈ R, X i ∈ descend b j x
  bound : ∀ z ∈ descend b j x, ((R.filter fun i => X i = z).card:ℝ) ≤ K
  tail : ∀ i ∈ R, G.tail i = G.root (X i)
  fixed : ∀ i ∈ R, Local (outgoing G (X i)) i (fun π => u π i)

variable {X : ι → Point} {K : ℝ} {u : Perm ι → ι → ℝ}

lemma Tickets.total (ht : Tickets G j x R X K u) (h : Refined b m ε) (hk : 0 ≤ K) :
    ∑ i ∈ R, levy G j x (X i) ≤ K * (2 * skipped G j x + (2*ε + charge m) * vol b j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) ht.cover]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (levy_total h G j x) hk)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [Finset.sum_congr rfl (g:=fun _ => levy G j x z)
    (fun i hi => congrArg (levy G j x) (Finset.mem_filter.mp hi).2),
    Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ht.bound z hz) (levy_nn _ _ _ _)

lemma Tickets.test (ht : Tickets G j x R X K u) {i : ι} (hi : i ∈ R) :
    avg G.weight (fun π => u π i)/2 ≤
      avg G.weight (fun π => u π i * shareOf (mass G j x) (cap b m j) π i) + levy G j x (X i) := by
  unfold levy
  split
  next hz =>
    exact local_test (site_primary hz) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.tail _ hi⟩)
      (ht.fixed i hi) j x
  next =>
    have hn := G.unit.nonneg fun π => mul_nonneg (ht.nn π i)
      (share_bounds (mass_le G j x) π i).1
    linarith only [hn,G.unit.bound (fun π => ht.le π i)]

lemma Tickets.sum (ht : Tickets G j x R X K u) (h : Refined b m ε) (hk : 0 ≤ K) :
    avg G.weight (fun π => ∑ i, u π i)/2 ≤
      avg G.weight (fun π => share G j x π (u π)) +
        K * (2 * skipped G j x + (2*ε + charge m) * vol b j) := by
  have h₁ := Finset.sum_le_sum (s := R) (fun i hi => ht.test (i:=i) hi)
  rw [Finset.sum_add_distrib,← Finset.sum_div,← avg_sum _ R (fun i π => u π i),
    ← avg_sum _ R (fun i π => u π i * shareOf (mass G j x) (cap b m j) π i)] at h₁
  have he (π) : (∑ i ∈ R, u π i) = ∑ i, u π i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ht.outside _ hi π)
  have hx (π) : (∑ i ∈ R, u π i * shareOf (mass G j x) (cap b m j) π i) =
      share G j x π (u π) :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [ht.outside _ hi π,zero_mul])
  simp only [he,hx] at h₁
  exact h₁.trans (add_le_add le_rfl (ht.total h hk))

theorem Tickets.compare (ht : Tickets G j x R X K u) (h : Refined b m ε) (hk : 0 ≤ K)
    {B : ℝ} (hB : 0 ≤ B) :
    B * avg G.weight (fun π => ∑ i, u π i) ≤
      avg G.weight (fun π => gram π (u π) (u π)) + B^2 * (1/2 + charge m) +
        2*B*K * (2 * skipped G j x + (2*ε + charge m) * vol b j) := by
  have hb : 0 < b := by obtain ⟨_,_,_,_,_,hb,_⟩ := h; exact hb.budget.bpos
  linarith only [insert_rows hb G j x u B,
    mul_le_mul_of_nonneg_left (ht.sum h hk) hB]

end Bulk.Net.Mosaic
