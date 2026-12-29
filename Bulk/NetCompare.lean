module

public import Bulk.NetMean

/-! # Testing arbitrary unions of cycles in a local window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {ε : ℝ} {f : Perm ι → ι → ℝ}

lemma conditional (hb : Wide b a) (he : 0 ≤ ε) (hk : k ≤ j)
    (hs : Scale b m a P.card k ε) (hm : 0 < mass G.weight P R) (hf : CycleTest f) (x y : Point) :
    (∑ i ∈ pane G R j x k y, Wire.field G.weight P R f i) ≤
      (pane G R j x k y).card / ((pool G R j x).card:ℝ) *
        (∑ i ∈ pool G R j x, Wire.field G.weight P R f i) + sliceError j ε * cap b m k := by
  obtain ⟨φ,hv,hd⟩ := G.uniform.cycle_energy G.unit.nn hm hf G.fixed
  have hb' := hb.size
  have hl := G.cap (show 0 < b by omega) k
  by_cases h : (pool G R j x).Nonempty
  · have h1 := pane_mean hb he hs hv hd j x y
    have h2 := pane_mean hb he (hs.mono hb hk) hv hd j x x
    rw [full_pane] at h2
    exact ratio_error hl.le (boost_ge _) he (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr (Finset.card_pos.mpr h)) (pane_card G R _ _ _ _)
      (pool_lower hb' (pool_nonempty h)) h1 h2
  · have h1 := Finset.not_nonempty_iff_eq_empty.mp h
    have h2 := Finset.subset_empty.mp ((pane_sub G R j x k y).trans h1.subset)
    simp only [h1,h2,Finset.sum_empty,mul_zero,zero_add]
    unfold sliceError boost
    positivity

lemma conditional_sum (G : Network ι V b m) (P R T : Finset ι) (f : Perm ι → ι → ℝ) :
    (∑ i ∈ T, Wire.field G.weight P R f i) =
      avg (slice G.weight P R) (fun π => ∑ i ∈ T, f π i) :=
  (avg_sum _ T (fun i π => f π i)).symm

theorem compare (G : Network ι V b m) (hb : Wide b a) (he : 0 ≤ ε) (hk : k ≤ j)
    (hs : Scale b m a P.card k ε) (hf : CycleTest f) (x y : Point) :
    avg G.weight (fun π => ∑ i ∈ pane G (active π P) j x k y, f π i) ≤
      avg G.weight (fun π => (pane G (active π P) j x k y).card /
        ((pool G (active π P) j x).card:ℝ) * ∑ i ∈ pool G (active π P) j x, f π i) +
      sliceError j ε * cap b m k := by
  let u (R : Finset ι) := ((pane G R j x k y).card:ℝ) / (pool G R j x).card
  let w := G.weight
  have h (R) (hr : 0 < mass w P R) :
      avg (slice w P R) (fun π => (∑ i ∈ pane G R j x k y, f π i) -
        u R * ∑ i ∈ pool G R j x, f π i) ≤ sliceError j ε * cap b m k := by
    have h1 := conditional (G := G) hb he hk hs hr hf x y
    rw [conditional_sum,conditional_sum] at h1
    rw [avg_sub,avg_left,sub_le_iff_le_add']
    exact h1
  rw [← sub_le_iff_le_add',← avg_sub]
  exact slice_bound G.unit P (fun R π => (∑ i ∈ pane G R j x k y, f π i) -
    u R * ∑ i ∈ pool G R j x, f π i) h

end Bulk.Net
