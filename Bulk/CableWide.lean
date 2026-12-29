module

public import Bulk.CableShort

/-! # A long displacement is exponentially unlikely even after widening its entire leg -/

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


lemma wider (hh : 0 < h) (x : Space) :
    ENNReal.ofReal (heat h x) ≤
      ENNReal.ofReal (Real.exp (3 - ‖x‖^2/(8*h))) * ENNReal.ofReal (heat (2*h) x) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_sub,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _)]
  exact (FreePaths.heat_wider hh x).trans (mul_le_mul_of_nonneg_right
    (by linarith [Real.add_one_le_exp 3]) (Unfold.heat_nonneg (by positivity) _))

lemma plain (hh : 0 < h) (x : Space) :
    heat h x ≤ 4 * heat (2*h) x := by
  have he : 1 ≤ Real.exp (‖x‖^2/(8*h)) := Real.one_le_exp (by positivity)
  exact (le_mul_of_one_le_right (Unfold.heat_nonneg hh _) he).trans (FreePaths.heat_wider hh x)

def tiny (j : ℕ) := ENNReal.ofReal (Real.exp (-(j+1:ℝ)))

lemma widen (hL : 0 < L) (hh : 0 < h) (ht : 128*((j+1:ℝ)*h) ≤ L^2)
    (w : Leg j) (y : Space) (hb : ¬Small L w y) :
    legKernel (heat h) w (fun _ => y) ≤ tiny j * legKernel (heat (2*h)) w (fun _ => y) := by
  let X := fun i => Gauge.after w y i - w i
  have hu (i) := wider hh (X i)
  refine le_trans (prod_le_prod' (s:=univ) (fun i _ => hu i)) ?_
  rw [prod_mul_distrib]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),← Real.exp_sum]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  unfold Small at hb
  push Not at hb
  obtain ⟨i,hi⟩ := hb
  have h₁ : 4*(j+1:ℝ) ≤ ‖X i‖^2/(8*h) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [ht,pow_le_pow_left₀ (by positivity : 0 ≤ L/2)
      (show L/2 ≤ ‖X i‖ from hi) 2]
  have h₂ := single_le_sum (f:=fun i => ‖X i‖^2/(8*h)) (fun _ _ => by positivity) (mem_univ i)
  linarith only [h₁,h₂]

end Bulk.Cable
