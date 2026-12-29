module

public import Bulk.PorchCap

/-! # Tail bound for the entire exterior exposure -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Porch
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
open BoseGas2D.Gas (pairSum pairSum_comp links lintegral_comp_relabel)
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi blockKernel blockNext)
open Harbor
open Cove Quay Basin


def spill (L h R b M : ℝ) (O : Fin m → Space) (k : ℕ) (_ : Perm (Fin n)) (Y : Paths n j) :=
  Deck.flag (M < seen L h R b O k Y)

lemma spill_bound (hv : IsRepulsive v) (hL : 0 < L)
    (hh : 0 < h) (hf : h ≤ 1/2) (hb : 0 < b) (ha : 0 ≤ α)
    (ht : k*duration h j*d ≤ 1) (hδ : 0 < δ) (he : δ ≤ d*b^3) (hH : 0 ≤ H)
    (T R : ℝ) (O : Fin m → Space) (n : ℕ) :
    sample hv hL T n j (spill L h R b (total δ * H) O k) ≤
      fac (-(α*H)) * sample hv hL T n j (Quay.lift (fun _ => tilt L R α O)) := by
  let w := price (j:=j) h b k
  have hw : ∀ u, 0 ≤ w u := price_nn hh hb k
  have hm (u : Fin (j+1)) := slice_meas (tilt_meas L R α O n) u
  have hx (π : Perm (Fin n)) (Y : Paths n j) :
      spill L h R b (total δ * H) O k π Y ≤
        ∑ u, share w α H u * slice (tilt L R α O) u π Y := by
    unfold spill Deck.flag
    split
    next hl =>
      exact above (f:=fun u => population L R O (fun i => Y i u)) hw ha
        ((mul_le_mul_of_nonneg_right (price_le hh hf hb ht hδ he) hH).trans_lt hl)
    exact zero_le
  refine (mix hv hL T hm hx).trans ?_
  simp_rw [uniform hv hL T (tilt_meas L R α O n)]
  rw [← Finset.sum_mul]
  exact mul_le_mul_left (shares hw α H) _

end Bulk.Porch
