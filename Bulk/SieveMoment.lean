module

public import Bulk.SieveNext

/-! # High moments under joint bounds with no independence assumption -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve

open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {F : Ω → Finset Point} {Z : ℝ}

def pay (b j : ℕ) (a : Finset Point → ℝ) (A : Finset Point) :=
  ∑ U ∈ sets b j, a U * mark (U ⊆ A)

lemma pay_nn {a : Finset Point → ℝ} (ha : ∀ U, 0 ≤ a U) (A : Finset Point) :
    0 ≤ pay b j a A :=
  Finset.sum_nonneg fun U _ => mul_nonneg (ha U) (mark_nn _)

def joint (w : Ω → ℝ) (F : Ω → Finset Point) (S : Finset Point) :=
  ∑ x, w x * mark (S ⊆ F x)

def charge (w : Ω → ℝ) (F : Ω → Finset Point) (b j : ℕ) (p : ℝ) (S : Finset Point) (r : ℕ) :=
  ∑ x, w x * mark (S ⊆ F x) * pay b j (small b j p) (F x)^r

lemma peel (w : Ω → ℝ) (F : Ω → Finset Point) (b j : ℕ) (p : ℝ) (S : Finset Point) (r : ℕ) :
    charge w F b j p S (r+1) =
      ∑ U ∈ sets b j, small b j p U * charge w F b j p (S ∪ U) r := by
  unfold charge
  simp only [pow_succ,← mul_assoc]
  conv_lhs =>
    enter [2,x]
    rhs
    unfold pay
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.union_subset_iff,mark_and]
  ring

lemma moment (hb : 24 ≤ b) (hp : Fine b p) (hZ : 0 ≤ Z)
    (h : ∀ U ⊆ region b j, joint w F U ≤ Z * p^U.card)
    (r : ℕ) (hs : S ⊆ region b j) (hd : S.card + r*j ≤ j*j) :
    charge w F b j p S r ≤ Z * p^S.card * budget b j ^ r := by
  induction r generalizing S with
  | zero => simpa only [charge,joint,pow_zero,mul_one] using h S hs
  | succ r ih =>
    have hB : 0 ≤ budget b j := by unfold budget vol;positivity
    have hh := Nat.succ_mul r j
    rw [hh] at hd
    rw [peel,pow_succ,show Z * p^S.card * (budget b j ^ r * budget b j) =
        Z * budget b j ^ r * (p^S.card * budget b j) by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (small_step hb hp (by omega : S.card ≤ j*j))
      (by positivity : 0 ≤ Z * budget b j ^ r))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun U hu => ?_
    by_cases hU : short j U
    · unfold short at hU
      have ha := Finset.card_union_le S U
      have hc := ih (Finset.union_subset hs (Finset.mem_powerset.mp hu)) (by omega)
      refine (mul_le_mul_of_nonneg_left hc (coeff_nn hp.1 (short j) U (b := b) (j := j))).trans_eq ?_
      unfold small
      ring
    · rw [coeff_vanish hU]
      simp

end Bulk.Sieve
