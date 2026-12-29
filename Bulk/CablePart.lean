module

public import Bulk.CableFree
public import Bulk.CableUnion

/-! # Control of the phase observation for each fixed lift of a permutation -/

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


def error (n j : ℕ) := (n:ℝ≥0∞) * tiny j * 4^n * 2

lemma part_le (hv : Measurable v) (hL : 0 < L) (hh : 0 < h)
    (ht : 128*((j+1:ℝ)*h) ≤ L^2) (l : ℕ) (z : Space) (π : Perm (Fin n))
    (u : Fin n → Fin 3 → ℤ) :
    part v L h l j z π u ≤
      trace L π u (gridKernel (energy v L l) h j) * ENNReal.ofReal (Vector.tariff z u) +
        error n j * trace L π u (freeKernel (2*((j+1:ℝ)*h))) := by
  have hm : Measurable (weight (j:=j) v L h l π u) := measurable_gasWeight hv L h l j n π u
  have hf (i : Fin n) : Measurable (fun P : Paths n j => tiny j * free L h π u i P * 2) :=
    ((free_meas ..).const_mul _).mul_const _
  refine le_trans (lintegral_mono (fun P => Cable.union v hL hh ht l z π u P)) ?_
  rw [lintegral_add_left (show Measurable (fun P : Paths n j =>
    weight v L h l π u P * ENNReal.ofReal (Vector.tariff z u)) from hm.mul_const _),
    lintegral_mul_const _ hm,lintegral_finsetSum _ (fun i _ => hf i)]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [trace,cellVol,Unfold.lintegral_gridKernel_eq hv hh]
    rfl
  refine le_trans (b:=∑ _i : Fin n, tiny j *
    (4^n * trace L π u (freeKernel (2*((j+1:ℝ)*h)))) * 2) (sum_le_sum fun i _ => ?_) ?_
  · rw [lintegral_mul_const' _ _ (by norm_num),lintegral_const_mul' _ _
        (show tiny j ≠ ∞ from ENNReal.ofReal_ne_top)]
    exact mul_le_mul_left (mul_le_mul_right (bound L hh π u i j) _) _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,error]
  exact le_of_eq (by ring)

end Bulk.Cable
