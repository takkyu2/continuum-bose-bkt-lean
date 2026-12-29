module

public import Bulk.CableChange

/-! # A common integrable majorant for the widened leg terms -/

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


def trace (L : ℝ) (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ)
    (K : (Fin n → Space) → (Fin n → Space) → ℝ) :=
  ∫⁻ X, ENNReal.ofReal (K X (fun i => X (π i) + period L (u i))) ∂cellVol L n

lemma average (hh : 0 < h) (i w : Fin n) (X Y : Space) (j : ℕ) :
    (∫⁻ Q : Fin j → Space, legKernel (heat (stretch h i w))
      (Fin.cons X Q : Leg j) (fun _ => Y)) ≤
      4 * ENNReal.ofReal (heat (2*((j+1:ℝ)*h)) (Y-X)) := by
  have ht : 0 < stretch h i w := by unfold stretch;split <;> positivity
  rw [lintegral_free_leg ht]
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [stretch]
  split
  · rw [show (j+1:ℝ)*(2*h)=2*((j+1:ℝ)*h) by ring]
    linarith [Unfold.heat_nonneg (show 0 < 2*((j+1:ℝ)*h) by positivity) (Y-X)]
  exact plain (by positivity) _

lemma bound (L : ℝ) (hh : 0 < h) (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ)
    (i : Fin n) (j : ℕ) :
    (∫⁻ P : Paths n j, free L h π u i P ∂Measure.pi fun _ => planeLegs L j) ≤
      4^n * trace L π u (freeKernel (2*((j+1:ℝ)*h))) := by
  rw [lintegral_family_planeLegs L (free_meas ..),trace,cellVol,restrict_cell_pi,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun X => ?_
  let Y := fun w => X (π w) + period L (u w)
  let f := fun w (Q : Fin j → Space) =>
    legKernel (heat (stretch h i w)) (Fin.cons (X w) Q : Leg j) (fun _ => Y w)
  have hm (w) : Measurable (f w) := by unfold f;fun_prop
  rw [volume_pi]
  simp only [free,liftKernel_eq,Fin.cons_zero]
  refine le_trans (le_of_eq (RareArms.lintegral_prod_confM (ν:=volume) hm)) ?_
  refine le_trans (prod_le_prod' (s:=univ) fun w _ => average hh i w (X w) (Y w) j) ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => Unfold.heat_nonneg (by positivity) _)]
  exact le_rfl

end Bulk.Cable
