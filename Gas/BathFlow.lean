module

public import Gas.BathInsert
public import BoseGas2D.Gas.LoopChainTools

/-! # The winding-resolved bath satisfies the translation hypotheses -/

@[expose] public section
noncomputable section

open MeasureTheory Set Equiv
open scoped ENNReal

namespace BoseGas2D.Gas.Bath
open Disk LoopChain

abbrev W := Fin 2 → ℤ

variable {j n k : ℕ} {L ρ h : ℝ}

def jump (L h : ℝ) (w w' : Leg j) := ∑' u, liftKernel L h u w w'

def flows (L h : ℝ) (σ : Perm (Fin n)) (H : W → ℝ≥0∞) (v : Paths j n) :=
  ∑' r : Fin n → W, (∏ i, liftKernel L h (r i) (v i) (v (σ i))) * H (∑ i, r i)

def weight (ρ L h : ℝ) (m : ℕ) (σ : Perm (Fin n)) (H : W → ℝ≥0∞) (v : Paths j n) :=
  flows L h σ H v * boltz (E ρ L h m) v

lemma flows_one (L h : ℝ) (σ : Perm (Fin n)) (v : Paths j n) :
    flows L h σ (fun _ => 1) v = links (jump L h) σ v := by
  simp only [flows, mul_one, links, jump]
  exact (Unfold.prod_tsum fun i u => liftKernel L h u (v i) (v (σ i))).symm

lemma flows_meas (L h : ℝ) (σ : Perm (Fin n)) (H : W → ℝ≥0∞) :
    Measurable (flows (j := j) L h σ H) := by
  unfold flows
  exact Measurable.tsum fun r => (Finset.measurable_fun_prod _ fun i _ =>
    Unfold.measurable_liftKernel L h (r i) (measurable_pi_apply i)
      (measurable_pi_apply (σ i))).mul_const _

lemma weight_meas (ρ L h : ℝ) (m : ℕ) (σ : Perm (Fin n)) (H : W → ℝ≥0∞) :
    Measurable (weight (j := j) ρ L h m σ H) :=
  (flows_meas L h σ H).mul (measurable_boltz (measurable_legEnergy (measurable_disk ρ) L h m j))

lemma lift_move (L h : ℝ) (r : W) (u v : Leg j) (a b : Plane) :
    liftKernel L h r (fun s => u s+a) (fun s => v s+b) =
      legKernel (heat h) u (fun _ => v 0 + b + period L r - a) := by
  rw [liftKernel, Unfold.legKernel_split, Unfold.legKernel_split]
  simp only [add_sub_add_right_eq_sub]
  rw [show v 0 + b + period L r - (u (Fin.last j) + a) =
    v 0 + b + period L r - a - u (Fin.last j) by abel]

lemma lift_same (L h : ℝ) (r : W) (u v : Leg j) (a : Plane) :
    liftKernel L h r (fun s => u s + a) (fun s => v s + a) = liftKernel L h r u v := by
  rw [lift_move, Unfold.liftKernel_eq,
    show v 0 + a + period L r - a = v 0 + period L r by abel]

lemma lift_period (L h : ℝ) (r : W) (u v : Leg j) (a b : W) :
    liftKernel L h r (fun s => u s + period L a) (fun s => v s + period L b) =
      liftKernel L h (r + (b - a)) u v := by
  rw [lift_move, Unfold.liftKernel_eq, Unfold.period_add, Unfold.period_sub,
    show v 0 + period L b + period L r - period L a =
      v 0 + (period L r + (period L b - period L a)) by abel]

lemma periodic_weight (ρ L h : ℝ) (m : ℕ) (σ : Perm (Fin n)) (H : W → ℝ≥0∞) :
    Periodic L (weight (j := j) ρ L h m σ H) := by
  intro v a
  have hi (i l : Fin n) : E ρ L h m (shift v (period L ∘ a) i) (shift v (period L ∘ a) l) =
      E ρ L h m (v i) (v l) :=
    (energy_period ρ L h m (v i) _ (a i)).trans
      ((legEnergy_comm _ _ _ _ _ _).trans
        ((energy_period ρ L h m (v l) (v i) (a l)).trans (legEnergy_comm _ _ _ _ _ _)))
  have he : boltz (E ρ L h m) (shift v (period L ∘ a)) = boltz (E ρ L h m) v := by
    simp only [boltz, pairSum, hi]
  rw [weight, he, weight]
  congr 1
  let d : Fin n → W := fun i => a (σ i) - a i
  have hd : ∑ i, d i = 0 := by
    unfold d
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ a, sub_self]
  unfold flows
  conv_rhs => rw [← (Equiv.addRight d).tsum_eq]
  refine tsum_congr fun r => ?_
  simp only [Equiv.coe_addRight, Pi.add_apply, Finset.sum_add_distrib, hd, add_zero]
  congr 1
  exact Finset.prod_congr rfl fun i _ => lift_period L h (r i) (v i) (v (σ i)) (a i) (a (σ i))

lemma translated_weight (ρ L h : ℝ) (m : ℕ) (σ : Perm (Fin n)) (H : W → ℝ≥0∞)
    (v : Paths j n) (y : Plane) :
    weight ρ L h m σ H (shift v (fun _ => y)) = weight ρ L h m σ H v := by
  have hi (i l : Fin n) : E ρ L h m (shift v (fun _ => y) i) (shift v (fun _ => y) l) =
      E ρ L h m (v i) (v l) := energy_shift ρ L h m (v i) (v l) y
  have hf (r : W) (i l : Fin n) : liftKernel L h r (shift v (fun _ => y) i)
      (shift v (fun _ => y) l) = liftKernel L h r (v i) (v l) := lift_same L h r (v i) (v l) y
  simp only [weight,flows,boltz,pairSum,hi,hf]

end BoseGas2D.Gas.Bath
