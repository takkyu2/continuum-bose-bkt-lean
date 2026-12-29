module

public import Bulk.RelayMove

/-! # Two endpoints at a time, meeting across perpendicular planes -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset


open BoseGas2D Bulk.Cubic Layers

variable {n M j h : ℕ} [NeZero n] {c : ℝ}

def charge (z : Ends n) : Charge n := pin (z false) - pin (z true)

variable (z : Ends n)

def anchor (i : Slot j) : Ends n := fun b =>
  ((z b).1 + offset i, (z b).2.1, (z b).2.2 + offset i)

def toHere (i : Slot j) := charge z - charge (anchor z i)

theorem toHere_zero (i : Slot 0) : toHere z i = 0 := by
  have hi : offset i = 0 := by simp [offset]
  have h : anchor z i = z := by ext b <;> simp [anchor,hi]
  rw [toHere,h,sub_self]

def onPlane (t : Bool) (i : Slot j) (x : Bool → Planar.Vertex n) : Ends n :=
  fun b => site (lane z b t i) (x b)

def mark (t : Bool) (i : Slot j) (b : Bool) : Planar.Vertex n :=
  (base (z b) (if t then b else !b) + offset i, (z b).2.1)

theorem onPlane_self (t : Bool) (i : Slot j) :
    onPlane z t i (mark z t i) = anchor z i := by
  funext b
  cases t <;> cases b <;> rfl

theorem across (i : Slot j) (k : Slot h) :
    onPlane z true k (mark z true i) = onPlane z false i (mark z false k) := by
  funext b
  cases b <;> rfl

def meet (i : Slot j) (b : Bool) : Planar.Vertex n :=
  (base (z (!b)) (!b) + offset i, (z false).2.1)

theorem meet_eq (i : Slot j) :
    charge (onPlane z false i (meet z i)) = 0 := by
  exact sub_self _

theorem lane_pair (t : Bool) (i : Slot j) (x y : Bool → Planar.Vertex n) {m : Mask n}
    (h : ∀ b, Good M c j b (lane z b t i) (x b) (y b) m) :
    Can (total (field M m)) (band z t i)
      (charge (onPlane z t i x) - charge (onPlane z t i y)) (pairCost c j) := by
  have hd : Disjoint ({(false,lane z false t i)} : Set (Index n)) {(true,lane z true t i)} := by
    simp
  unfold Good at h
  have hp := (h false).mul (h true).rev hd
  rw [band_pair,pairCost]
  convert hp using 1
  unfold charge onPlane
  abel

def outTest (M : ℕ) (c : ℝ) (b : Bool) (i : Slot j) (k : Slot (j+1)) :=
  Good M c j b (lane z b false i) (mark z false i b) (mark z false k b)

def inTest (M : ℕ) (c : ℝ) (b : Bool) (k : Slot (j+1)) (i : Slot j) :=
  Good M c (j+1) b (lane z b true k) (mark z true i b) (mark z true k b)

def lastTest (M : ℕ) (c : ℝ) (b : Bool) (i : Slot j) :=
  Good M c j b (lane z b false i) (mark z false i b) (meet z i b)

theorem link_of_good (i : Slot j) (k : Slot (j+1)) {m : Mask n}
    (h1 : ∀ b, outTest z M c b i k m) (h2 : ∀ b, inTest z M c b k i m) :
    link (total (field M m)) (band z false i) (band z true k) (toHere z i) (toHere z k)
      (pairCost c j) (pairCost c (j+1)) := by
  have hu := lane_pair z false i (mark z false i) (mark z false k) h1
  have hv := lane_pair z true k (mark z true i) (mark z true k) h2
  refine ⟨_,_,?_,hu,hv⟩
  rw [onPlane_self,onPlane_self,across]
  unfold toHere
  abel

theorem final_of_good (i : Slot j) {m : Mask n} (h : ∀ b, lastTest z M c b i m) :
    Can (total (field M m)) (band z false i) (charge z - toHere z i) (pairCost c j) := by
  have hu := lane_pair z false i (mark z false i) (meet z i) h
  rw [onPlane_self, meet_eq,sub_zero] at hu
  rw [toHere,sub_sub_cancel]
  exact hu

theorem range_step (i : Slot j) (k : Slot (j+1)) (t b : Bool) :
    1 + Planar.supDist (mark z t i b) (mark z t k b) ≤ 64 * 32^j := by
  let x := base (z b) (if t then b else !b)
  have h1 : (x + offset i - (x + offset k) : ZMod n) =
      ((↑(offset i) - ↑(offset k) : ℤ) : ZMod n) := by push_cast; abel
  have h2 : (((↑(offset i) - ↑(offset k) : ℤ) : ZMod n)).valMinAbs.natAbs ≤
      (↑(offset i) - ↑(offset k) : ℤ).natAbs :=
    ZMod.natAbs_min_of_le_div_two n _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  have h3 := (offset_bounds k).2
  rw [pow_succ] at h3
  have h4 := (offset_bounds i).2
  unfold Planar.supDist mark
  simp only [sub_self,ZMod.valMinAbs_zero,Int.natAbs_zero,max_eq_left (Nat.zero_le _)]
  rw [h1]
  omega

theorem range_final (hn : n < 64 * 32^j) (x y : Planar.Vertex n) :
    1 + Planar.supDist x y ≤ 64 * 32^j := by
  have h1 := ZMod.natAbs_valMinAbs_le (x.1 - y.1)
  have h2 := ZMod.natAbs_valMinAbs_le (x.2 - y.2)
  unfold Planar.supDist
  omega

end Bulk.Relay
