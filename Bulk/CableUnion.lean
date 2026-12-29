module

public import Bulk.CableChange

/-! # The exceptional union is charged once to each possible long leg -/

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


lemma union (v : Space → ℝ≥0∞) (hL : 0 < L) (hh : 0 < h)
    (ht : 128*((j+1:ℝ)*h) ≤ L^2) (l : ℕ) (z : Space) (π : Perm (Fin n))
    (u : Fin n → Fin 3 → ℤ) (P : Paths n j) :
    weight v L h l π u P * Track.lossAt L z π P ≤
      weight v L h l π u P * ENNReal.ofReal (Vector.tariff z u) +
        ∑ i, tiny j * free L h π u i P * 2 := by
  by_cases hb : ∀ i, Small L (P i) (P (π i) 0 + period L (u i))
  · rw [Track.lossAt,exact_phase hL z π u P hb,Vector.tariff]
    exact le_add_right le_rfl
  obtain ⟨i,hi⟩ := not_forall.mp hb
  refine le_trans ?_ (le_add_left (single_le_sum (fun _ _ => zero_le) (mem_univ i)))
  refine mul_le_mul' (change_leg v hL hh ht l i hi) ?_
  have he := Complex.abs_re_le_norm (wave (Gauge.phase L z π P))
  rw [norm_wave,abs_le] at he
  unfold Track.lossAt loss
  refine le_trans (b:=ENNReal.ofReal 2) (ENNReal.ofReal_le_ofReal (by linarith)) (by norm_num)

end Bulk.Cable
