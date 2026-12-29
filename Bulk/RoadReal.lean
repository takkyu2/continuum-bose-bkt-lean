module

public import Bulk.RoadConditional

/-! # Choosing mark and degree parameters independently of density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Road
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open Cove Porch Sail Basin Quay
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
variable {π : Perm (Fin n)} {i w' : Fin n} {N : ℝ}
open Gate Wire
variable {F : Fin n → Space} {I W : Finset (Fin n)} {P : Finset (Fin m)} {o : Space}


def cap (A δ : ℝ) := (((3*A)^3*64)/δ) / (2*portion 1)

lemma cap_pos (ha : 0 < A) (hδ : 0 < δ) : 0 < cap A δ := by
  have := portion_pos 1;unfold cap;positivity

lemma packing_eq (hd : 0 < d) (hb : 0 < b) (he : d*b^3 = δ) (A : ℝ) :
    packing (A/√d) b = cap A δ / √d := by
  subst δ
  unfold packing cap
  have hp := portion_pos 1
  rw [← mul_div_assoc,div_pow,pow_succ (√d),Real.sq_sqrt hd.le]
  field_simp
  <;> ring

lemma prices {X J c y : ℝ} (hd : 0 < d) (hb : 0 < b) (he : d*b^3 = δ)
    (hD : 0 < D) (hy : M ≤ y)
    (hm : 24*y ≤ X/2*J) (hp : c*cap A δ ≤ D*(X/2))
    (hc : Real.exp 1*(u*J)+y ≤ c) (hs : Real.exp 1*(u*J^2)*√d ≤ y) (m : ℕ) :
    Prices (A/√d) b D M (J*√d) (X/2*(m/√d)) (u*(m/√d)) (m*y) (m*c) m := by
  refine ⟨hD,mul_le_mul_of_nonneg_left hy (by positivity),?_,?_,?_,?_⟩
  · convert mul_le_mul_of_nonneg_left hm (show 0 ≤ (m:ℝ) by positivity) using 1 <;> field_simp <;> ring
  · rw [packing_eq hd hb he]
    convert mul_le_mul_of_nonneg_left hp (show 0 ≤ m/√d by positivity) using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left hc (show 0 ≤ (m:ℝ) by positivity) using 1 <;> field_simp <;> ring
  convert mul_le_mul_of_nonneg_left hs (show 0 ≤ (m:ℝ) by positivity) using 1 <;> field_simp <;> ring

end Bulk.Road
