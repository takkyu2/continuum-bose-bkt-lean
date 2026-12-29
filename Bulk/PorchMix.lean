module

public import Bulk.PorchPrice
public import Bulk.PorchCover

/-! # Deterministic exposure bound by populations on the time slices -/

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


def population (L R : ℝ) (O : Fin m → Space) (P : Cove.Vec Space n) := ∑ i, Cane.field L R O (P i)

def seen (L h R b : ℝ) (O : Fin m → Space) (k : ℕ) (Y : Paths n j) :=
  ∑ u : Fin (j+1), price h b k u * population L R O (fun i => Y i u)

lemma pop_nn (L R : ℝ) (O : Fin m → Space) (P : Cove.Vec Space n) : 0 ≤ population L R O P :=
  sum_nonneg fun _ _ => ENNReal.toReal_nonneg

lemma seen_nn (hh : 0 < h) (hb : 0 < b) (L R : ℝ) (O : Fin m → Space) (k : ℕ) (Y : Paths n j) :
    0 ≤ seen L h R b O k Y :=
  sum_nonneg fun _ _ => mul_nonneg (price_nn hh hb _ _) (pop_nn _ _ _ _)

lemma hazard_le (hh : 0 < h) (hb : 0 < b) (hl : b ≤ L)
    (hs : ∀ i ∈ S, ∀ w ∈ S, i ≠ w → b ≤ torusNorm L (X i-X w))
    (ho : Cane.Separated L R O) (hR : 0 < R) (hr : 3*r ≤ 2*R)
    (hx : ∀ i ∈ S, Mast.At L R O (X i)) (k : ℕ) (Y : Paths n j) :
    ∑ i ∈ S, hazard L h r k (X i) Y ≤ seen L h R b O k Y := by
  let F (u : Fin (j+1)) (i : Fin k) (w : Fin n) (z : ι) :=
    focus L r (age (duration h j) (phase h u) i) (X z) (Y w u)
  have he (z : ι) : hazard L h r k (X z) Y =
      ∑ u, h * ∑ i, ∑ w, F u i w z := by
    simp only [hazard,visit,F,← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm (f:=fun u i => ∑ w, focus L r
      (age (duration h j) (phase h u) i) (X z) (Y w u))]
    exact sum_congr rfl fun i _ => Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm,seen]
  refine sum_le_sum fun u _ => ?_
  rw [← Finset.mul_sum,price,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  rw [Finset.sum_comm,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm,population,Finset.mul_sum]
  exact sum_le_sum fun w _ => localized
    (age_nn (duration_pos hh j) (phase_nn hh u) (phase_le hh u) i) hb hl hs ho hR hr hx (Y w u)

end Bulk.Porch
