module

public import Bulk.ShiftBox

/-! # A rectangle or a single atom suffices for the box estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {m n k j : ℕ}

lemma subset_floor {S : Finset ℕ} {c b : ℝ} {f : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hS : S ⊆ range (n+1))
    (hc : c ≤ ∑ i ∈ S, coin n i) (hb : 0 ≤ b) (h : ∀ i ∈ S, b ≤ f i) :
    c*b ≤ ∑ i ∈ range (n+1), coin n i * f i := by
  apply (mul_le_mul_of_nonneg_right hc hb).trans
  rw [sum_mul]
  exact (sum_le_sum (s:=S) (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (coin_nn n i))).trans
    (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => mul_nonneg (coin_nn _ _) (hf _)))

lemma rect_floor {I J K : Finset ℕ} {c b : ℝ} {f : ℕ → ℕ → ℕ → ℝ}
    (hf : ∀ i j k, 0 ≤ f i j k)
    (hI : I ⊆ range (n+1)) (hJ : J ⊆ range (n+1)) (hK : K ⊆ range (n+1))
    (hc : 0 ≤ c) (hi : c ≤ ∑ i ∈ I, coin n i) (hj : c ≤ ∑ j ∈ J, coin n j)
    (hk : c ≤ ∑ k ∈ K, coin n k) (hb : 0 ≤ b)
    (h : ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K, b ≤ f i j k) : c^3*b ≤ box n f := by
  rw [show c^3*b = c*(c*(c*b)) by ring]
  refine subset_floor (fun k => sum_nonneg fun j _ => mul_nonneg (coin_nn _ _)
    (sum_nonneg fun i _ => mul_nonneg (coin_nn _ _) (hf _ _ _))) hK hk (by positivity) ?_
  intro k hk'
  refine subset_floor (fun j => sum_nonneg fun i _ => mul_nonneg (coin_nn _ _) (hf _ _ _))
    hJ hj (by positivity) ?_
  intro j hj'
  exact subset_floor (fun i => hf i j k) hI hi hb (fun i hi' => h i hi' j hj' k hk')

lemma window_floor (hm : 4 ≤ m) {f : ℕ → ℕ → ℕ → ℝ} (hf : ∀ i j k, 0 ≤ f i j k)
    (h : ∀ i ∈ window m, ∀ j ∈ window m, ∀ k ∈ window m, 1 ≤ f i j k) :
    alpha^3 ≤ box (2*m) f := by
  simpa using rect_floor hf (window_sub hm) (window_sub hm) (window_sub hm)
    alpha_pos.le (window_mass hm) (window_mass hm) (window_mass hm) zero_le_one h

lemma target_floor {f : ℕ → ℕ → ℕ → ℝ} (hf : ∀ i j k, 0 ≤ f i j k)
    {i j k : ℕ} {U b : ℝ} (hm : 1 ≤ m) (hU : 2*U ≤ m)
    (hi : |(i:ℝ)-m| ≤ U) (hj : |(j:ℝ)-m| ≤ U) (hk : |(k:ℝ)-m| ≤ U)
    (hb : 0 ≤ b) (h : b ≤ f i j k) : localMass m U ^ 3 * b ≤ box (2*m) f := by
  have hs (a : ℕ) (ha : |(a:ℝ)-m| ≤ U) : ({a} : Finset ℕ) ⊆ range (2*m+1) := by
    have e : (a:ℝ) ≤ 2*m := by linarith [le_abs_self ((a:ℝ)-m)]
    exact singleton_subset_iff.mpr (mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast e)))
  have hp (a : ℕ) (ha : |(a:ℝ)-m| ≤ U) : localMass m U ≤ ∑ x ∈ ({a}:Finset ℕ), coin (2*m) x :=
    by simpa using coin_target hm hU ha
  exact rect_floor hf (hs _ hi) (hs _ hj) (hs _ hk) (by unfold localMass;positivity)
    (hp _ hi) (hp _ hj) (hp _ hk) hb (by simpa using h)

end Bulk.RelayShift
