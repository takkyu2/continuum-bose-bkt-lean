module

public import Bulk.BayFixed

/-! # One-label gains for the continuum heat kernel on the cover -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}

def planeFree (v : Space → ℝ≥0∞) (L t : ℝ) (P Q : Vec Space (n+1)) (i : Fin (n+1)) :=
  walk t (P i) (Q i) * lifted v L t (rest i P) (rest i Q)

lemma limit_steps (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (P Q : Vec Space n) :
    Tendsto (fun j : ℕ => steps v L (t/(j+1)) (cutoff hv hL) j P Q) atTop
      (𝓝 (lifted v L t P Q)) := by
  rw [lifted,plane_eq hv hL ht]
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_gridKernel_energy hv.measurable L ht (cutoff hv hL) P Q)

theorem plane_gain (hv : IsRepulsive v) (hc : Cover v A) (hi : 0 < strength v)
    (hr : ∀ x, R < ‖x‖ → v x = 0) (hL : 0 < L) (ht : 1 ≤ t)
    (hk : 0 < k) (hs : L / k ≤ √t) (P Q : Vec Space (n+1))
    (S : Finset (Fin (n+1))) (hS : 2*k^3 ≤ S.card) :
    ENNReal.ofReal (1 + rate v A R / √t) * (S.card * lifted v L t P Q) ≤
      ∑ i ∈ S, planeFree v L t P Q i := by
  have hl {b : ℕ} (X Y : Vec Space b) :
      Tendsto (fun m => steps v L (mesh t m) (cutoff hv hL) (4*m+3) X Y)
        atTop (𝓝 (lifted v L t X Y)) :=
    (limit_steps hv hL (zero_lt_one.trans_le ht) X Y).comp finer
  unfold planeFree
  refine le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (hl P Q)
      (Or.inr (ENNReal.natCast_ne_top _))) (Or.inr ENNReal.ofReal_ne_top))
    (tendsto_finsetSum _ (fun i _ => ENNReal.Tendsto.const_mul (hl (rest i P) (rest i Q))
      (Or.inr (walk_fin _ _ _)))) ?_
  exact (mesh_small t).mono (fun m hm => mesh_gain hv hc hi hr hL ht hk hs P Q S hS m hm)

end Bulk.Bay
