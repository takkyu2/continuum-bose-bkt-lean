module

public import Bulk.RoadPrice

/-! # Averaging the shortage bound over the actual permutation and mesh -/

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


def bill (L h R r s H b D M α : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n))
    (Y : Paths n j) :=
  ENNReal.ofReal (chance (markWeight α) (Few L h R r s H b D M O k π Y))

lemma average {P y : ℝ} (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ)
    (ho : Cane.Separated L A O) (ha : 0 < A) (hm : 0 < m)
    (hb : 0 < b) (hr : b ≤ R) (hl : b ≤ L)
    (hR : 5*r+3*R ≤ 2*A) (hg : 3*R+b ≤ 2*A) (hs : s ≤ R)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hk : k*α ≤ 1/2)
    (hp : Prices R b D M α N u (m*y) C m) (hy : 4+P ≤ y) (n j : ℕ) (h H : ℝ) :
    sample hv hL T n j (bill L h R r s H b D M α O k) ≤
      fac (-(m*P))*sample hv hL T n j (fun _ _ => 1) +
      sample hv hL T n j (Gate.miss L h R A r s H b (2*N) u O k) := by
  refine Quay.compare hv hL (fun _ => measurable_const) (fun π Y => ?_)
  rw [mul_one]
  by_cases he : Available L h R A r s H b (2*N) u O k π Y
  · exact le_add_right (ENNReal.ofReal_le_ofReal ((conditional ho ha hb hr hl hR hg hs
      hα hα' hk hp he).trans (overhead hy hm)))
  rw [Gate.miss,Deck.flag,ite_eq_left he]
  exact le_add_left (ENNReal.ofReal_le_one.mpr ((Sail.law hα hα').chance_le _))

end Bulk.Road
