module

public import Bulk.CoveRay

/-! # The two-body loss after the continuum limit -/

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

lemma ray_lim (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (p : Space) :
    Tendsto (fun j : ℕ => ∫⁻ y, ray v L (t/(j+1)) (cutoff hv hL) j p y y)
      atTop (𝓝 (∫⁻ y, ∫⁻ z, lifted v L t (duo p y) (duo y z))) := by
  let m := cutoff hv hL
  have hm (j : ℕ) : Measurable fun w : Space × Space =>
      steps v L (t/(j+1)) m j (duo p w.1) (duo w.1 w.2) := by
    exact (step_meas (n:=2) hv.measurable L (t/(j+1)) m j).comp
      (show Measurable (fun w : Space × Space => (duo p w.1,duo w.1 w.2)) by unfold duo; fun_prop)
  have hb (j : ℕ) (y z : Space) : steps v L (t/(j+1)) m j (duo p y) (duo y z) ≤
      walk t p y * walk t y z :=
    (ENNReal.ofReal_le_ofReal ((isDominated_gridKernel hv.measurable L ht m j).le _ _)).trans_eq
      (duo_free ht _ _ _ _)
  have hi (y : Space) : (∫⁻ z, walk t p y * walk t y z) = walk t p y := by
    rw [lintegral_const_mul' _ _ (walk_fin _ _ _),walk_int ht,mul_one]
  refine tendsto_lintegral_of_dominated_convergence (walk t p) (fun j =>
    (hm j).lintegral_prod_right') (fun j => .of_forall fun y =>
      (lintegral_mono (hb j y)).trans_eq (hi y)) (by rw [walk_int ht]; simp) ?_
  refine .of_forall fun y => tendsto_lintegral_of_dominated_convergence
    (fun z => walk t p y * walk t y z) (fun j => (hm j).comp measurable_prodMk_left)
    (fun j => .of_forall (hb j y)) (by rw [hi];exact walk_fin _ _ _) (.of_forall fun z => ?_)
  rw [lifted,plane_eq hv hL ht]
  exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_gridKernel_energy hv.measurable L ht m _ _)

lemma plane_loss (hv : IsRepulsive v) (hc : Cover v A) (hL : 0 < L) (ht : 0 < t) (p : Space) :
    (∫⁻ y, ∫⁻ z, lifted v L t (duo p y) (duo y z)) +
      ENNReal.ofReal (unitCost A) * (ENNReal.ofReal t * impact v t) ≤ 1 := by
  refine le_of_tendsto (Tendsto.add (ray_lim hv hL ht p) tendsto_const_nhds) ?_
  filter_upwards [(Trotter.tendsto_step t).eventually (ge_mem_nhds one_pos)] with j hj
  have hh : 0 < t/((j:ℝ)+1) := by positivity
  have hx := mesh_loss hv hc hL hh hj j p
  rwa [Nat.cast_succ,mul_div_cancel₀ _ (by positivity : (j:ℝ)+1 ≠ 0)] at hx

end Bulk.Cove
