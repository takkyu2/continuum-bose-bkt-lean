module

public import Bulk.CoveBath
public import Bulk.CoveTensor

/-! # Integrating away the final coordinate of the interacting pair -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

open Half

def keep (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (p q : Space) :=
  ENNReal.ofReal (Real.exp (-h * energy v L m (duo p q)))

def ray (v : Space → ℝ≥0∞) (L h : ℝ) (m j : ℕ) : Field :=
  fun p q y => ∫⁻ z, steps v L h m j (duo p q) (duo y z)

lemma duo_free (hh : 0 < h) (p q y z : Space) :
    ENNReal.ofReal (freeKernel h (duo p q) (duo y z)) = walk h p y * walk h q z := by
  simp only [duo,walk,Unfold.ofReal_freeKernel hh,Fin.prod_univ_succ,univ_eq_empty,
    prod_empty,mul_one,put_zero,put_succ]

lemma before (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (m : ℕ) (p q y z : Space) :
    steps v L h m 0 (duo p q) (duo y z) =
      keep v L h m p q * (walk h p y * walk h q z) := by
  rw [steps,Cut.ofReal_gridKernel_zero hh,duo_free hh]
  rfl

lemma ray_zero (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (m : ℕ) (p q y : Space) :
    ray v L h m 0 p q y = keep v L h m p q * walk h p y := by
  simp only [ray,before v L hh,← mul_assoc]
  rw [lintegral_const_mul _ (by fun_prop),walk_int hh,mul_one]

lemma keep_fin (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (p q : Space) :
    keep v L h m p q ≠ ∞ := ENNReal.ofReal_ne_top

lemma ray_step (hv : IsRepulsive v) (L : ℝ) (hh : 0 < h) (m j : ℕ) (p q y : Space) :
    ray v L h m (j+1) p q y =
      keep v L h m p q * pour h (ray v L h m j) p q y := by
  unfold ray
  simp_rw [step_join hv.measurable L hh]
  have hm : Measurable fun w : Space × Vec Space 2 =>
      steps v L h m 0 (duo p q) w.2 * steps v L h m j w.2 (duo y w.1) := by
    exact Measurable.mul ((step_meas hv.measurable L h m 0).comp
      (measurable_const.prodMk measurable_snd)) ((step_meas hv.measurable L h m j).comp
        (measurable_snd.prodMk (show Measurable (fun w : Space × Vec Space 2 => duo y w.1) by unfold duo; fun_prop)))
  rw [lintegral_lintegral_swap hm.aemeasurable,volume_pi,
    duo_int volume hm.lintegral_prod_left',pour,← lintegral_const_mul' _ _ (keep_fin _ _ _ _ _ _)]
  refine lintegral_congr fun a => ?_
  rw [← mul_assoc,← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (keep_fin _ _ _ _ _ _) (walk_fin _ _ _))]
  refine lintegral_congr fun b => ?_
  simp only [before v L hh,mul_assoc]
  rw [lintegral_const_mul' _ _ (keep_fin _ _ _ _ _ _),lintegral_const_mul' _ _ (walk_fin _ _ _),
    lintegral_const_mul' _ _ (walk_fin _ _ _)]

end Bulk.Cove
