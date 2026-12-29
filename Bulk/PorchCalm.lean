module

public import Bulk.PorchSpill

/-! # Joint control of the first population and the time-weighted exterior exposure -/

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


def Calm (L h R b M H : ℝ) (O : Fin m → Space) (k : ℕ) (Y : Paths n j) :=
  population L R O (Harbor.head Y) ≤ H ∧ seen L h R b O k Y ≤ M * H

def bad (L h R b M H : ℝ) (O : Fin m → Space) (k : ℕ) (_ : Perm (Fin n)) (Y : Paths n j) :=
  Deck.flag (¬ Calm L h R b M H O k Y)

lemma both (hv : IsRepulsive v) (hL : 0 < L)
    (hh : 0 < h) (hf : h ≤ 1/2) (hb : 0 < b) (ha : 0 ≤ α)
    (ht : k*duration h j*d ≤ 1) (hδ : 0 < δ) (he : δ ≤ d*b^3) (hH : 0 ≤ H)
    (T R : ℝ) (O : Fin m → Space) (n : ℕ) :
    sample hv hL T n j (bad L h R b (total δ) H O k) ≤
      2*(fac (-(α*H)) * sample hv hL T n j (Quay.lift (fun _ => tilt L R α O))) := by
  let U : Perm (Fin n) → Paths n j → ℝ≥0∞ := Quay.lift (fun _ => tilt L R α O)
  have hm (π : Perm (Fin n)) : Measurable (U π) :=
    (tilt_meas _ _ _ _ _).comp (Anchor.head_meas _ _)
  have hx (π : Perm (Fin n)) (Y : Paths n j) :
      bad L h R b (total δ) H O k π Y ≤
        fac (-(α*H)) * U π Y + spill L h R b (total δ*H) O k π Y := by
    unfold bad spill Deck.flag
    split
    next h₀ =>
      by_cases hp : total δ*H < seen L h R b O k Y
      · rw [ite_eq_left hp];exact le_add_left le_rfl
      have hu : H < population L R O (Harbor.head Y) :=
        lt_of_not_ge fun hh => h₀ ⟨hh,le_of_not_gt hp⟩
      refine le_add_right ?_
      unfold U Quay.lift tilt
      rw [fac_mul,← fac_zero,fac_le]
      linarith only [mul_le_mul_of_nonneg_left hu.le ha]
    exact zero_le
  rw [two_mul]
  exact (Quay.compare hv hL hm hx).trans (add_le_add le_rfl
    (spill_bound hv hL hh hf hb ha ht hδ he hH T R O n))

end Bulk.Porch
