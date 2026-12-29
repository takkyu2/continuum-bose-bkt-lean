module

public import Bulk.PorchPoint

/-! # Exterior points far from every terminal contribute zero -/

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


lemma on_site (ho : Cane.Separated L R O) (hR : 0 < R)
    (hz : ∃ i, torusNorm L (z-O i) < 4*R) :
    1 ≤ Cane.field L R O z := by
  obtain ⟨i,hi⟩ := hz
  have he := Cane.field_val ho hR z
  have hs : 1 ≤ Cane.cloud L R O z := by
    unfold Cane.cloud
    refine le_trans ?_ (single_le_sum (f:=fun j =>
      Lagoon.disk L (4*R) (O j) z + Inlet.mix L R (O j) z) (fun _ _ => zero_le) (mem_univ i))
    exact le_add_right (by simp [Lagoon.disk,Shoal.Inside,hi])
  rw [he,ENNReal.one_le_ofReal] at hs
  exact hs

lemma localized (ht : 0 ≤ t) (hb : 0 < b) (hl : b ≤ L)
    (hs : ∀ i ∈ S, ∀ w ∈ S, i ≠ w → b ≤ torusNorm L (X i-X w))
    (ho : Cane.Separated L R O) (hR : 0 < R) (hr : 3*r ≤ 2*R)
    (hx : ∀ i ∈ S, Mast.At L R O (X i)) (z : Space) :
    ∑ i ∈ S, focus L r t (X i) z ≤ limit b t * Cane.field L R O z := by
  by_cases hz : ∃ j, torusNorm L (z-O j) < 4*R
  · exact (point ht hb hl hs z r).trans (le_mul_of_one_le_right (limit_nn _ _ hb) (on_site ho hR hz))
  have he (i : ι) (hi : i ∈ S) : focus L r t (X i) z = 0 := by
    obtain ⟨p,hp⟩ := hx i hi
    change torusNorm L (X i-O p) < 2*R at hp
    unfold focus
    exact ite_eq_right (fun h => hz ⟨p,by linarith [triangle L z (X i) (O p)]⟩)
  rw [sum_eq_zero he]
  exact mul_nonneg (limit_nn _ _ hb) ENNReal.toReal_nonneg

end Bulk.Porch
