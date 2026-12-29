module

public import Bulk.RoutePrice

/-! # Split the failure certificates before summing out their random trials -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve

open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}

abbrev sets (b j : ℕ) := (region b j).powerset

def coeff (b j : ℕ) (p : ℝ) (H : Finset Point → Prop) (U : Finset Point) :=
  tabulate b j fun T => if H T then part p U T else 0

def short (j : ℕ) (T : Finset Point) : Prop := 32 * T.card ≤ j
abbrev small (b j : ℕ) (p : ℝ) := coeff b j p (short j)
abbrev big (b j : ℕ) (p : ℝ) := coeff b j p (fun T => ¬ short j T)

lemma coeff_nn (hp : 0 ≤ p) (H : Finset Point → Prop) (U : Finset Point) :
    0 ≤ coeff b j p H U :=
  tabulate_nn (fun _ => ite_nonneg (part_nn hp _ _) le_rfl) _ _

lemma price_split (b j : ℕ) (p : ℝ) (U : Finset Point) :
    price b j p U = small b j p U + big b j p U := by
  simp only [price,small,big,coeff,tabulate,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun T _ => ?_
  by_cases h : short j T <;> simp [h]

lemma coeff_apply (b j : ℕ) (p : ℝ) (H : Finset Point → Prop) (f : Finset Point → ℝ) :
    ∑ U ∈ sets b j, coeff b j p H U * f U =
      tabulate b j fun T => if H T then addFlags (region b j) p f T else 0 := by
  have he (T : Finset Point) :
      (if H T then addFlags (region b j) p f T else 0) =
      ∑ U ∈ sets b j, (if H T then part p U T else 0) * f U := by
    by_cases h : H T <;> simp [h,addFlags,sets]
  simp_rw [he]
  rw [tabulate_sum b j (sets b j) (fun U T => (if H T then part p U T else 0) * f U)]
  simp only [coeff,tabulate,Finset.sum_mul]

lemma coeff_vanish (h : ¬ short j U) (b : ℕ) (p : ℝ) :
    small b j p U = 0 := by
  have hm (T : Finset Point) : (if short j T then part p U T else 0) = 0 := by
    split
    · have ha : ¬ U ⊆ T := fun hu => h ((Nat.mul_le_mul_left 32
        (Finset.card_le_card hu)).trans (by assumption))
      simp [part,ha]
    · rfl
  simp only [small,coeff,tabulate,hm,Finset.sum_const_zero]

def Fine (b : ℕ) (p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ (b:ℝ)^6 * (2 * p) * b^96 ≤ 1/8

lemma Fine.scale (hp : Fine b p) (hb : 1 ≤ b) (d : ℕ) (hd : d ≤ 96) :
    (b:ℝ)^6 * (2*p*b^d) ≤ 1/8 := by
  rw [← mul_assoc]
  have : 0 ≤ p := hp.1
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (show (1:ℝ) ≤ b by exact_mod_cast hb) hd) (by positivity)).trans hp.2.2

lemma large_sum (hb : 1 ≤ b) (hp : Fine b p) (j : ℕ) :
    ∑ U ∈ sets b j, big b j p U * p^U.card ≤ 1/4 := by
  have h0 := hp.1
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  let q := 2*p*(b:ℝ)^96
  have h1 := tabulate_small hb (by unfold q; positivity : 0 ≤ q) (hp.scale hb 96 le_rfl) j
  apply (mul_le_mul_iff_right₀ (show 0 < vol b j by unfold vol; positivity)).mp
  rw [big,coeff_apply b j p _ (fun U => p^U.card)]
  conv_lhs => unfold tabulate; simp only [Finset.mul_sum]
  refine le_trans ?_ (h1.trans_eq (by ring))
  apply tabulate_mono
  intro T ht
  by_cases h : ¬ short j T
  · rw [ite_eq_left h,addFlags_exp ht,mul_comm]
    unfold short at h
    unfold q vol
    rw [mul_pow (2*p),← pow_mul,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb' (by omega)) (by positivity)
  · rw [ite_eq_right h,mul_zero]
    unfold q; positivity

end Bulk.Sieve
