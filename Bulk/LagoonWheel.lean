module

public import Bulk.LagoonLast

/-! # Weighting the open end of a marked cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lagoon
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}

lemma price_diag (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (π : Perm (Fin n)) (k : ℕ) (i : Fin n)
    (P : Vec Space n) :
    price B F π k i P (P ∘ π) = if fullTrail π k i then F (P ((π^k) i)) else B := by
  cases k <;> simp [price,lastPos,pow_succ',Perm.mul_apply]

lemma carry (π τ σ : Perm (Fin n)) (he : ∀ l, σ (π l) = τ (σ l)) (r : ℕ) (i : Fin n) :
    σ ((π^r) i) = (τ^r) (σ i) := by
  induction r with
  | zero => simp
  | succ j ih => rw [pow_succ',Perm.mul_apply,he,ih,pow_succ',Perm.mul_apply]

lemma price_rel (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (π τ σ : Perm (Fin n))
    (he : ∀ l, σ (π l) = τ (σ l)) (k : ℕ) (i : Fin n) (P Q : Vec Space n) :
    price B F π k i (P ∘ σ) (Q ∘ σ) = price B F τ k (σ i) P Q := by
  cases k <;> simp only [price,fullTrail_map σ he,lastPos,Function.comp_apply,carry π τ σ he]

def prize (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (B : ℝ≥0∞) (F : Space → ℝ≥0∞)
    (k : ℕ) (π : Perm (Fin n)) (i : Fin n) (P Q : Vec Space n) :=
  price B F π k i P Q * masked hv hL ht (trail π i k) P Q

def wheel (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (B : ℝ≥0∞) (F : Space → ℝ≥0∞)
    (k : ℕ) (i : Fin n) (P Q : Vec Space n) :=
  ∑ π : Perm (Fin n), prize hv hL ht B F k π i P (Q ∘ π)

lemma wheel_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (B : ℝ≥0∞) (hF : Measurable F)
    (k : ℕ) (i : Fin n) {Ω : Type} [MeasurableSpace Ω] {P Q : Ω → Vec Space n}
    (hP : Measurable P) (hQ : Measurable Q) :
    Measurable fun w => wheel hv hL ht B F k i (P w) (Q w) := by
  refine Finset.measurable_sum _ fun π _ => Measurable.mul ?_ (masked_meas hv hL ht _ hP (by fun_prop))
  unfold price
  by_cases he : fullTrail π k i
  · simp only [if_pos he]
    cases k <;> simp only [lastPos,Function.comp_apply] <;> fun_prop
  simp only [if_neg he]; exact measurable_const

lemma wheel_rel (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (B : ℝ≥0∞) (F : Space → ℝ≥0∞)
    (k : ℕ) (i : Fin n) (P Q : Vec Space n) (σ : Perm (Fin n)) :
    wheel hv hL ht B F k i (P ∘ σ) (Q ∘ σ) = wheel hv hL ht B F k (σ i) P Q := by
  rw [wheel,wheel,← Equiv.sum_comp σ.symm.permCongr]
  refine sum_congr rfl fun π _ => ?_
  have he (l : Fin n) : σ (σ.symm.permCongr π l) = π (σ l) := by simp
  have hq : (Q ∘ σ) ∘ σ.symm.permCongr π = (Q ∘ π) ∘ σ := by funext l; simp [he]
  rw [prize,prize,hq,masked_rel,trail_map σ he,price_rel B F _ _ σ he]

lemma wheel_zero (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (B : ℝ≥0∞) (F : Space → ℝ≥0∞)
    (i : Fin n) (P Q : Vec Space n) : wheel hv hL ht B F 0 i P Q = F (P i) * symHeat v L t P Q := by
  simp only [wheel,prize,price,fullTrail,trail_empty,card_empty,if_true,lastPos,masked_empty,
    ← mul_sum,heat_bose]

end Bulk.Lagoon
