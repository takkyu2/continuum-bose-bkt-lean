module

public import Bulk.CableWide
public import Bulk.CablePlanes

/-! # Widen exactly one leg and discard nonnegative interaction costs on the error term -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cable
open MeasureTheory Finset Unfold Limit Kernel Classical Filter Topology
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.Phase (loss loss_nonneg measurable_loss wave norm_wave)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t h r β C R : ℝ} {n m j k l : ℕ}
    {x y z : Space} {π : Perm (Fin n)} {P : Paths n j} {u : Fin n → Fin 3 → ℤ}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}


def stretch (h : ℝ) (i w : Fin n) := if w = i then 2*h else h

def free (L h : ℝ) (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) (i : Fin n)
    (P : Paths n j) := ∏ w, liftKernel L (stretch h i w) (u w) (P w) (P (π w))

lemma free_meas (L h : ℝ) (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) (i : Fin n) :
    Measurable (free (j:=j) L h π u i) :=
  Finset.measurable_fun_prod _ fun _ _ => by fun_prop

lemma cost_le (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (l : ℕ) (P : Paths n j) :
    ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h l) P)) ≤ 1 := by
  rw [pairSum_legEnergy]
  exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hh.le (sum_nonneg fun _ _ => Unfold.energy_nonneg v L l _))))

lemma change_leg (v : Space → ℝ≥0∞) (hL : 0 < L) (hh : 0 < h)
    (ht : 128*((j+1:ℝ)*h) ≤ L^2) (l : ℕ) (i : Fin n)
    (hb : ¬Small L (P i) (P (π i) 0 + period L (u i))) :
    weight v L h l π u P ≤ tiny j * free L h π u i P := by
  refine le_trans (mul_le_of_le_one_right' (cost_le v L hh l P)) ?_
  have he (w : Fin n) : liftKernel L h (u w) (P w) (P (π w)) ≤
      (if w = i then tiny j else 1) *
        liftKernel L (stretch h i w) (u w) (P w) (P (π w)) := by
    by_cases hw : w = i
    · subst w
      rw [ite_eq_left rfl,stretch,ite_eq_left rfl,liftKernel_eq,liftKernel_eq]
      exact widen hL hh ht _ _ hb
    simp [stretch,hw]
  refine (prod_le_prod' (fun i (_ : i ∈ univ) => he i)).trans ?_
  rw [prod_mul_distrib]
  simp [free]

end Bulk.Cable
