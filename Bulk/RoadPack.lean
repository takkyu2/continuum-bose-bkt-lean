module

public import Bulk.RoadPool

/-! # The number of separated endpoints at one site -/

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


def packing (R b : ℝ) := ((3*R)^3/(b/4)^3) / (2*portion 1)

lemma packing_pos (hR : 0 < R) (hb : 0 < b) : 0 < packing R b := by
  have := portion_pos 1;unfold packing;positivity

lemma pack (ho : ∀ i ∈ I, torusNorm L (F i-o) < 3*R)
    (hs : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → b ≤ torusNorm L (F i-F l))
    (hb : 0 < b) (hr : b ≤ R) (hl : b ≤ L) : (I.card:ℝ) ≤ packing R b := by
  have hL := hb.trans_le hl
  have hR := hb.trans_le hr
  have ht : 0 < (3*R)^2 := by positivity
  have he : √((3*R)^2) = 3*R := Real.sqrt_sq (by positivity)
  have hh := sum_heat (show 2*(b/4) < L by linarith) ht (show 0 < b/4 by positivity)
    (by rw [he];linarith) F I (fun i hi l hli h => by linarith [hs i hi l hli h]) o
  have hu := le_trans (sum_le_sum (s:=I) (fun i hi => reach hL ht (x:=F i) (y:=o)
    (s:=1) (by rw [he,one_mul,Choice.torusNorm_sub_comm];exact (ho i hi).le))) hh
  have hk := Packing.K_pos
  have hp := portion_pos 1
  have hc := crest_pos ht
  rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hu
  unfold crest at hu
  rw [he] at hu
  unfold packing
  field_simp at hu ⊢
  linarith

end Bulk.Road
