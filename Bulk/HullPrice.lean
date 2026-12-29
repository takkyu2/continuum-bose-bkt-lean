module

public import Bulk.HullMean

/-! # Trading a projected endpoint moment for a local exponential moment -/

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

lemma moment (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x) (hx : 0 ≤ x) (r m : ℕ) :
    (ENNReal.ofReal x)^r *
      ((m ! : ℝ≥0∞)⁻¹ * project L (fun p => ENNReal.ofReal (f p)) r m (Keel.diag v L (1/T))) ≤
      (r ! : ℝ≥0∞) * laplace v L T x f (r+m) := by
  rw [by_tuples hv hL (one_div_pos.mpr hT) hf.ennreal_ofReal,Pond.mass,laplace,mean,mean,
    mul_left_comm,mul_left_comm (r ! : ℝ≥0∞),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_left (coeff hf' hx _ P) _

lemma exchange (hα : K ≠ ∞) (hx : V ≠ ∞) (hu : U ≠ ∞)
    (h : ∀ p, K * g p ≤ U * (V * ENNReal.ofReal (f p)))
    (L : ℝ) (r m : ℕ) (J : Vec Space (r+m) → ℝ≥0∞) :
    K^r * ((m ! : ℝ≥0∞)⁻¹ * project L g r m J) ≤
      U^r * (V^r * ((m ! : ℝ≥0∞)⁻¹ * project L (fun p => ENNReal.ofReal (f p)) r m J)) := by
  rw [Keel.project,Keel.project,← mul_assoc (U^r),← mul_pow,mul_left_comm (K^r),
    mul_left_comm ((U*V)^r),← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hα),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.mul_ne_top hu hx))]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hs := prod_le_prod' (s:=univ) (fun i _ => h (P (left r m i)))
  simpa only [mul_pow,← mul_assoc U,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using hs

lemma price (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x) (hx : 0 ≤ x)
    (h : ∀ p, ENNReal.ofReal α * g p ≤ ENNReal.ofReal u *
      (ENNReal.ofReal x * ENNReal.ofReal (f p))) (r m : ℕ) :
    (ENNReal.ofReal α)^r * ((m ! : ℝ≥0∞)⁻¹ * project L g r m (Keel.diag v L (1/T))) ≤
      (r ! : ℝ≥0∞) * ((ENNReal.ofReal u)^r * laplace v L T x f (r+m)) := by
  rw [mul_left_comm (r ! : ℝ≥0∞)]
  exact (exchange ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top h L r m _).trans
    (mul_le_mul_right (moment hv hL hT hf hf' hx r m) _)

end Bulk.Hull
