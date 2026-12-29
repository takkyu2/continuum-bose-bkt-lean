module

public import BoseGas2D.Gas.SurviveUnion

/-! # Exponentially unlikely losses of a majority of the suppliers -/

public section
open Finset
open scoped ENNReal

namespace BoseGas2D.Gas.Survive

variable {ι κ : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma factorial_sum (U : Finset ι) (x : ℝ≥0∞) :
    ∑ D ∈ U.powerset, x ^ D.card = (1+x) ^ U.card := by
  simpa only [prod_const] using (prod_one_add (f := fun _ => x) U).symm

lemma hit_sum (W S : Finset ι) :
    (16:ℝ≥0∞)^(W ∩ S).card = ∑ D ∈ W.powerset, if D ⊆ S then (15:ℝ≥0∞)^D.card else 0 := by
  rw [← sum_filter,show W.powerset.filter (· ⊆ S) = (W ∩ S).powerset by
    ext D; simp,factorial_sum]
  norm_num

variable {G : Finset ι} {P : Finset (Finset ι)} {U V : Finset ι → ℝ≥0∞} {q Z Z' : ℝ≥0∞}

lemma hit_moment (h : ∀ D ⊆ G, ∑ S ∈ P with D ⊆ S, U S ≤ q^D.card * Z)
    (W : Finset ι) (hW : W ⊆ G) :
    ∑ S ∈ P, (16:ℝ≥0∞)^(W ∩ S).card * U S ≤ (1+15*q)^W.card * Z := by
  simp only [hit_sum W,Finset.sum_mul,ite_mul,zero_mul]
  rw [← factorial_sum,Finset.sum_mul,sum_comm]
  refine sum_le_sum fun D hD => ?_
  have hh := mul_le_mul_right (h D (subset_trans (mem_powerset.mp hD) hW)) ((15:ℝ≥0∞)^D.card)
  simpa only [sum_filter,mul_sum,mul_ite,mul_zero,mul_pow,mul_assoc] using hh

lemma hit_card (W : Finset κ) (C : κ → Finset ι)
    (hd : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → Disjoint (C x) (C y))
    (S T : Finset ι) (h : ∀ x ∈ W, (C x).card ≤ 2 * (C x ∩ (S ∪ T)).card) :
    (W.biUnion C).card ≤ 2 * (((W.biUnion C) ∩ S).card + ((W.biUnion C) ∩ T).card) := by
  have hpair : (↑W : Set κ).PairwiseDisjoint C := fun x hx y hy hxy => hd x hx y hy hxy
  have hcap : (↑W : Set κ).PairwiseDisjoint (fun x => C x ∩ (S ∪ T)) :=
    fun x hx y hy hxy => (hd x hx y hy hxy).mono (inter_subset_left) (inter_subset_left)
  have hh := sum_le_sum h
  rw [← card_biUnion hpair, ← Finset.mul_sum, ← card_biUnion hcap, ← biUnion_inter, inter_union_distrib_left] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (card_union_le _ _))

open Classical in
lemma majority {d : ℕ} (hq : q ≤ ENNReal.ofReal (1/128))
    (h : ∀ D ⊆ G, ∑ S ∈ P with D ⊆ S, U S ≤ q^D.card * Z)
    (h' : ∀ D ⊆ G, ∑ T ∈ P with D ⊆ T, V T ≤ q^D.card * Z')
    {C : κ → Finset ι} (W : Finset κ) (hG : ∀ x ∈ W, C x ⊆ G)
    (hK : ∀ x ∈ W, d ≤ (C x).card)
    (hd : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → Disjoint (C x) (C y)) :
    ∑ S ∈ P, ∑ T ∈ P, (if ∀ x ∈ W, (C x).card ≤ 2 * (C x ∩ (S ∪ T)).card
      then U S * V T else 0) ≤ ENNReal.ofReal (((1/2:ℝ)^d)^W.card) * (Z*Z') := by
  let R := W.biUnion C
  have hr : R ⊆ G := biUnion_subset.mpr hG
  have hsize : d*W.card ≤ R.card := by
    have hpair : (↑W : Set κ).PairwiseDisjoint C := fun x hx y hy hxy => hd x hx y hy hxy
    unfold R
    rw [card_biUnion hpair]
    simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum hK
  have hnum : (1 + 15*q)^2 ≤ (2:ℝ≥0∞) := by
    refine (pow_le_pow_left' (add_le_add_right (mul_le_mul_right hq 15) 1) 2).trans ?_
    rw [← ENNReal.ofReal_ofNat 15, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (show (1/2:ℝ)^R.card ≤ ((1/2:ℝ)^d)^W.card by
      rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hsize)) _)
  rw [← ENNReal.mul_le_mul_iff_right (by positivity : (4:ℝ≥0∞)^R.card ≠ 0) (by finiteness)]
  refine le_trans ?_ ((mul_le_mul' (hit_moment h R hr) (hit_moment h' R hr)).trans ?_)
  · rw [sum_mul_sum,Finset.mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun T _ => ?_
    split_ifs with he
    · rw [mul_mul_mul_comm ((16:ℝ≥0∞)^_), ← pow_add]
      exact mul_le_mul_left ((pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 4)
        (hit_card W C hd S T he)).trans_eq (by rw [pow_mul]; norm_num [R])) _
    · simp
  · rw [mul_mul_mul_comm ((1+15*q)^_), ← mul_assoc ((4:ℝ≥0∞)^R.card),
      ← sq, ← pow_mul, Nat.mul_comm, pow_mul]
    refine mul_le_mul_left ((pow_le_pow_left' hnum R.card).trans_eq ?_) _
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),← mul_pow]
    norm_num

open Classical in
theorem meet_bound {M : ℕ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 4*s ≤ t ∨ (s ≤ 1/128 ∧ (1/2:ℝ)^M ≤ t))
    (h : ∀ D ⊆ G, ∑ S ∈ P with D ⊆ S, U S ≤ ENNReal.ofReal s ^ D.card * Z)
    (h' : ∀ D ⊆ G, ∑ T ∈ P with D ⊆ T, V T ≤ ENNReal.ofReal s ^ D.card * Z')
    {C : κ → Finset ι} (W : Finset κ) (hG : ∀ x ∈ W, C x ⊆ G)
    (hK : ∀ x ∈ W, 4*M+1 ≤ (C x).card)
    (hd : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → Disjoint (C x) (C y)) :
    ∑ S ∈ P, ∑ T ∈ P, (if ∀ x ∈ W, (C x).card ≤ 2 * (C x ∩ (S ∪ T)).card
      then U S * V T else 0) ≤ ENNReal.ofReal (t^W.card) * (Z*Z') := by
  rcases ht with ht | ⟨ha,hb⟩
  · refine (sum_meet_le h h' W hG (fun x hx => by have := hK x hx; omega) hd).trans ?_
    rw [← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_pow (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ht _)) _
  · refine (majority (d := M) (ENNReal.ofReal_le_ofReal ha) h h' W hG
      (fun x hx => by have := hK x hx; omega) hd).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hb _)) _

end BoseGas2D.Gas.Survive
