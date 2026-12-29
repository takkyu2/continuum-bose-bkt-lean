module

public import Bulk.CurrentMixture

/-! # Changing an external field without differentiating the partition function -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}
variable {f : Space → ℝ} {ν : Measure Space} [IsFiniteMeasure ν] {x α β γ r₀ : ℝ}

def tilt (x a : ℝ) (f : Space → ℝ) (y : Space) :=
  ENNReal.ofReal (Real.exp (x + a*f y))

lemma tilt_meas (x a : ℝ) (hf : Measurable f) : Measurable (tilt x a f) := by
  unfold tilt;fun_prop

lemma factors_tilt (x a : ℝ) (f : Space → ℝ) (P : Vec Space n) :
    factors (tilt x a f) P = ENNReal.ofReal (Real.exp (n*x + a*∑ i, f (P i))) := by
  unfold factors tilt
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),← Real.exp_sum,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]

lemma exp_diff (x a b s : ℝ) :
    Real.exp (x+a*s) ≤ Real.exp (x+b*s) + (a-b)*(s*Real.exp (x+a*s)) := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((b-a)*s))
    (Real.exp_pos (x+a*s)).le
  rw [← Real.exp_add,show (b-a)*s+(x+a*s) = x+b*s by ring] at he
  linarith

lemma tilt_bound (v : Space → ℝ≥0∞) (L t x : ℝ)
    (hf : ∀ p, 0 ≤ f p) (h : b ≤ a) (P : Vec Space n) :
    weight v L t (tilt x a f) P ≤ weight v L t (tilt x b f) P +
      ENNReal.ofReal (a-b) * (probe (fun p => ENNReal.ofReal (f p)) P *
        weight v L t (tilt x a f) P) := by
  have hs : 0 ≤ ∑ i, f (P i) := sum_nonneg fun i _ => hf _
  have hd := sub_nonneg.mpr h
  have hh := ENNReal.ofReal_le_ofReal (exp_diff (n*x) a b (∑ i, f (P i)))
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hd,
    ENNReal.ofReal_mul hs,ENNReal.ofReal_sum_of_nonneg (fun i _ => hf _)] at hh
  simp only [weight,factors_tilt,probe,← mul_assoc,← add_mul]
  simp only [← mul_assoc] at hh
  exact mul_le_mul_left hh _

end Bulk.Current
