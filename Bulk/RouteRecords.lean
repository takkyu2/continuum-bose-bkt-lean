module

public import Bulk.RouteBound

/-! # Positive linear upper bounds for the number of discarded sites -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


abbrev region (b j : ℕ) : Finset Point := descend b j 0

lemma whole (b j : ℕ) (x : Point) : leaves b allSites j x = descend b j x := by
  induction j generalizing x with
  | zero => simp [allSites]
  | succ j ih => simp only [leaves_on b (show allSites (j+1) x from trivial),funext ih,descend_succ]

def records (b j k : ℕ) (z : Point) : Finset (Finset Point) :=
  (region b j).powerset.filter fun T => ∃ y, z ∈ descend b k y ∧ Sample b k y T

lemma records_size {k : ℕ} {z : Point} {T : Finset Point} (h : T ∈ records b j k z) :
    T ⊆ region b j ∧ T.card = 2^k := by
  obtain ⟨ht,_,_,h⟩ := Finset.mem_filter.mp h
  exact ⟨Finset.mem_powerset.mp ht,h.2.2.1⟩

lemma records_card (hb : 1 ≤ b) (j k : ℕ) (z : Point) :
    (records b j k z).card ≤ (b^6)^(2^k) := by
  rcases (records b j k z).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨S,hs⟩ := h
  obtain ⟨_,x,hx,_⟩ := Finset.mem_filter.mp hs
  refine le_trans (Finset.card_le_card ?_) ((choices_card b k x).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)))
  intro T ht
  obtain ⟨_,y,hy,h⟩ := Finset.mem_filter.mp ht
  rw [descend_unique hx hy]
  exact h.1

def tabulate (b j : ℕ) (f : Finset Point → ℝ) :=
  ∑ z ∈ region b j, ∑ k ∈ Finset.Icc 0 j, ∑ T ∈ records b j k z, f T

lemma tabulate_nn {f : Finset Point → ℝ} (hf : ∀ T, 0 ≤ f T) (b j : ℕ) :
    0 ≤ tabulate b j f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _

lemma tabulate_mono {f g : Finset Point → ℝ} (h : ∀ T ⊆ region b j, f T ≤ g T) :
    tabulate b j f ≤ tabulate b j g :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun T ht =>
    h T (records_size ht).1

lemma tabulate_small {p : ℝ} (hb : 1 ≤ b) (hp : 0 ≤ p) (h : (b:ℝ)^6 * p ≤ 1/8) (j : ℕ) :
    tabulate b j (fun T => p^T.card) ≤ vol b j / 4 := by
  have ht (z : Point) (k : ℕ) :
      ∑ T ∈ records b j k z, p^T.card ≤ (1/8:ℝ)^(2^k : ℕ) := by
    have h1 := Finset.sum_congr (rfl : records b j k z = _) fun T hT =>
      congrArg (fun i : ℕ => p^i) (records_size hT).2
    rw [h1,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (show ((records b j k z).card:ℝ) ≤ ((b:ℝ)^6)^(2^k) by exact_mod_cast records_card hb j k z)
      (by positivity : 0 ≤ p^(2^k : ℕ))).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h _
  refine (Finset.sum_le_sum (fun z (_ : z ∈ region b j) =>
    (Finset.sum_le_sum fun k _ => ht z k).trans
      (double_tail (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) j 0))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,region,cast_size];norm_num;linarith

end Bulk.Route
