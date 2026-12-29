module

public import Bulk.HullTuple

/-! # A factorial-normalized bound by one position moment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Hull
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] {n m j k r a : ℕ}
    {v : Space → ℝ≥0∞} {L T t s d : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}
    {e : Deck.Map (Fin n) k r} {hn : n = r*(k+1)+m} {P Q : Vec Space n}
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)
variable {M : Space → Space → ℝ≥0∞} {g : Space → ℝ≥0∞} {F : Space → Space → Prop}
    {J : Vec Space (r+m) → ℝ≥0∞}
open Keel Basin Current Lagoon
variable {f : Space → ℝ} {α B A c u b x R ε η C H : ℝ} {K V U W : ℝ≥0∞} {hT : 0 < T}

lemma by_tuples (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hg : Measurable g) (r m : ℕ) :
    (m ! : ℝ≥0∞)⁻¹ * project L g r m (Keel.diag v L t) =
      Pond.mass v L t (tuples (n:=r+m) g r) := by
  have hh : ∀ h : Fin r ↪ Fin (r+m),
      Measurable (fun P => product g h P * Keel.diag v L t P) := by
    intro h
    exact Measurable.mul (Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply (h i)))
      (diag_meas hv hL ht _)
  change _ = mean L fun P : Vec Space (r+m) => tuples g r P * Keel.diag v L t P
  simp only [tuples,Finset.sum_mul,mean]
  rw [lintegral_finsetSum _ (fun h _ => hh h)]
  simp_rw [integral hv hL ht]
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,discount (Fin r) (m:=m) (by simp)]

lemma proj_le (L : ℝ) (r m : ℕ) (J : Vec Space (r+m) → ℝ≥0∞)
    {g' : Space → ℝ≥0∞} (hh : ∀ x, g x ≤ g' x) :
    project L g r m J ≤ project L g' r m J :=
  lintegral_mono fun _ => mul_le_mul_left (prod_le_prod' fun i _ => hh _) _

lemma coeff (hf : ∀ x, 0 ≤ f x) (hx : 0 ≤ x) (r : ℕ) (P : Vec Space n) :
    (ENNReal.ofReal x)^r * tuples (fun p => ENNReal.ofReal (f p)) r P ≤
      (r ! : ℝ≥0∞) * fac (x*∑ i, f (P i)) := by
  have hp := sum_nonneg (s:=univ) (f:=fun i => f (P i)) (fun i _ => hf _)
  have hh := Real.pow_div_factorial_le_exp (x*∑ i, f (P i)) (mul_nonneg hx hp) r
  rw [div_le_iff₀ (by positivity),mul_comm (Real.exp _)] at hh
  refine le_trans (mul_le_mul_right (tuples_le _ r P) _) ?_
  rw [← mul_pow,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hf _),
    ← ENNReal.ofReal_mul hx,← ENNReal.ofReal_pow (mul_nonneg hx hp)]
  exact (ENNReal.ofReal_le_ofReal hh).trans_eq (by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast];rfl)

end Bulk.Hull
