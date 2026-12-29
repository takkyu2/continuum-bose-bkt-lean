module

public import Bulk.SieveTail

/-! # Conditional toll for an arbitrary sublaw of the original flags -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve

open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {F : Ω → Finset Point} {Z : ℝ}

lemma linear (w : Ω → ℝ) (F : Ω → Finset Point) (b j : ℕ) (a : Finset Point → ℝ) :
    ∑ x, w x * pay b j a (F x) = ∑ U ∈ sets b j, a U * joint w F U := by
  unfold pay joint
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma charge_sum {a : Finset Point → ℝ} (ha : ∀ U, 0 ≤ a U)
    (h : ∀ U ⊆ region b j, joint w F U ≤ Z * p^U.card) :
    ∑ U ∈ sets b j, a U * joint w F U ≤ Z * ∑ U ∈ sets b j, a U * p^U.card := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun U hu => (mul_le_mul_of_nonneg_left
    (h U (Finset.mem_powerset.mp hu)) (ha _)).trans_eq (mul_left_comm _ _ _)

theorem cost (hb : 24 ≤ b) (hp : Fine b p) (hZ : 0 ≤ Z)
    (hw : ∀ x, 0 ≤ w x) (h : ∀ U ⊆ region b j, joint w F U ≤ Z * p^U.card) :
    ∑ U ∈ sets b j, price b j p U * joint w F U ≤ (∑ x, w x) * (vol b j/2) + Z := by
  have hb' : 1 ≤ b := by omega
  have hnn := Finset.sum_nonneg (s := Finset.univ) (fun x _ => hw x)
  rcases eq_or_ne j 0 with rfl|hj
  · have ht : (b:ℝ)^6 * (2*p) ≤ 1/8 := by simpa using hp.scale hb' 0 (by decide)
    refine (charge_sum (price_nn hp.1 b 0) h).trans
      ((mul_le_mul_of_nonneg_left (price_small hb' hp.1 ht 0) hZ).trans ?_)
    simp only [vol,pow_zero]
    linarith
  have hh := short_bound hb hp hj hZ hw h
  rw [linear] at hh
  have hl := (charge_sum (a := big b j p) (coeff_nn hp.1 _) h).trans
    (mul_le_mul_of_nonneg_left (large_sum hb' hp j) hZ)
  simp_rw [price_split,add_mul,Finset.sum_add_distrib]
  exact (add_le_add hh hl).trans (by linarith)

end Bulk.Sieve
