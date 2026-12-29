module

public import Bulk.CoveTensor

/-! # Decoupling an interacting pair from the rest of a continuum kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open Half Filter Topology

lemma step_pair (hv : Measurable v) (L : ℝ) (hs : 0 < s) (m j : ℕ)
    (x y a b : Space) (X Y : Vec Space n) :
    steps v L s m j (put x (put y X)) (put a (put b Y)) ≤
      steps v L s m j (duo x y) (duo a b) * steps v L s m j X Y := by
  induction j generalizing x y X with
  | zero => exact pair_step v L hs m x y a b X Y
  | succ j ih =>
    let f (Z : Vec Space 2) := steps v L s m 0 (duo x y) Z * steps v L s m j Z (duo a b)
    let g (Z : Vec Space n) := steps v L s m 0 X Z * steps v L s m j Z Y
    have hf : Measurable f := ((step_meas hv L s m 0).comp measurable_prodMk_left).mul
      ((step_meas hv L s m j).comp measurable_prodMk_right)
    have hg : Measurable g := ((step_meas hv L s m 0).comp measurable_prodMk_left).mul
      ((step_meas hv L s m j).comp measurable_prodMk_right)
    rw [step_join hv L hs,step_join hv L hs,step_join hv L hs]
    simp only [volume_pi]
    refine le_trans ?_ (tensor volume hf hg).le
    refine lintegral_mono fun Z => ?_
    have he : put (Z 0) (put (drop Z 0) (drop (drop Z))) = Z := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    have hx := pair_step v L hs m x y (Z 0) (drop Z 0) X (drop (drop Z))
    have hy := ih (Z 0) (drop Z 0) (drop (drop Z))
    rw [he] at hx hy
    exact (mul_le_mul' hx hy).trans_eq (mul_mul_mul_comm _ _ _ _)

lemma plane_pair (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (x y a b : Space) (X Y : Vec Space n) :
    lifted v L t (put x (put y X)) (put a (put b Y)) ≤
      lifted v L t (duo x y) (duo a b) * lifted v L t X Y := by
  let m := cutoff hv hL
  have lim {k : ℕ} (P Q : Fin k → Space) :
      Tendsto (fun j : ℕ => steps v L (t / (j+1)) m j P Q) atTop (𝓝 (lifted v L t P Q)) := by
    rw [lifted,plane_eq hv hL ht]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_gridKernel_energy hv.measurable L ht m P Q)
  exact le_of_tendsto_of_tendsto' (lim _ _)
    (ENNReal.Tendsto.mul (lim _ _) (Or.inr ENNReal.ofReal_ne_top) (lim X Y)
      (Or.inr ENNReal.ofReal_ne_top)) fun j =>
    step_pair hv.measurable L (by positivity) m j x y a b X Y

end Bulk.Cove
