module

public import Bulk.SurfGramScale
public import Bulk.SurfJensen
public import Bulk.HalfPhysical
public import Bulk.Spatial

/-! # Uniform resampling in the canonical configuration space -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

abbrev V (L : ℝ) := ENNReal.ofReal (L^3)

lemma V_ne (hL : 0 < L) : V L ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hL 3)).ne'

lemma V_fin (L : ℝ) : V L ≠ ∞ := ENNReal.ofReal_ne_top

def flat (L : ℝ) := (V L)⁻¹ • Half.box L

lemma flat_prob (hL : 0 < L) : IsProbabilityMeasure (flat L) := by
  constructor
  rw [flat,Measure.smul_apply,smul_eq_mul,Half.box,Measure.restrict_apply_univ,
    Unfold.volume_cell hL]
  exact ENNReal.inv_mul_cancel (V_ne hL) (V_fin L)

lemma change_law (hL : 0 < L) (n : ℕ) :
    (V L)^n • law (flat L) (Fin n) = cellVol L n := by
  letI := flat_prob hL
  letI : IsFiniteMeasure (Half.box L) := isFiniteMeasure_restrict.mpr
    (by rw [Unfold.volume_cell hL];exact ENNReal.ofReal_ne_top)
  rw [cellVol,Unfold.restrict_cell_pi]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.smul_apply,smul_eq_mul,law, Measure.pi_pi]
  simp only [flat,Measure.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,← mul_assoc,← mul_pow, ENNReal.mul_inv_cancel (V_ne hL) (V_fin L),
    one_pow,one_mul]

def coeff (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (A : Finset (Fin n)) :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ X, ∫⁻ Y, symHeat v L (1/T) X (mix A X Y)
    ∂law (flat L) (Fin n) ∂cellVol L n

lemma coeff_square (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    Square (coeff v L T n) := by
  letI := flat_prob hL
  letI := isFiniteMeasure_cellVol hL n
  let t := 1/T/2
  have ht : 0 < t := by unfold t; positivity
  have h : ∀ X Y : Fin n → Space, (n ! : ℝ≥0∞) * symHeat v L (1/T) X Y =
      ∫⁻ Q, symHeat v L t X Q * symHeat v L t Y Q ∂cellVol L n := by
    intro X Y
    rw [← symHeat_gram hv hL ht,show 2*t = 1/T by unfold t;ring]
  have hf : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hh := gram (ν:=flat L) (measurable_symHeat hv hL ht) hf (ENNReal.natCast_ne_top _) h
  unfold coeff
  rw [← change_law hL n]
  simp only [lintegral_smul_measure,smul_eq_mul]
  exact (hh.scale _).scale _

end Bulk.Surf
