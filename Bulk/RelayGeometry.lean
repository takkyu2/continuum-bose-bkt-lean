module

public import Bulk.RelayScale

/-! # Disjoint blocks of auxiliary planes on the cubic torus -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset


open BoseGas2D Cubic Layers

variable {n j h : ℕ} [NeZero n]

abbrev Index (n : ℕ) := Bool × Layer n
abbrev Ends (n : ℕ) := Bool → Vertex n

def offset (i : Slot j) := 32^j - 1 + i.val

def Fits (n j : ℕ) := 2 * 32^j ≤ n

theorem Fits.down (hj : Fits n j) (hle : h ≤ j) : Fits n h :=
  (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hle)).trans hj

theorem final_level (hn : 2 ≤ n) : ∃ j, Fits n j ∧ n < 64 * 32^j := by
  let j := Nat.log 32 (n / 2)
  have h1 : 32^j ≤ n / 2 := Nat.pow_log_le_self _ (by omega)
  have h2 : n / 2 < 32^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h2
  exact ⟨j,by unfold Fits; omega,by omega⟩

theorem offset_bounds (i : Slot j) :
    32^j ≤ offset i + 1 ∧ offset i + 1 < 2*32^j := by
  have hi := i.isLt
  have hj : 0 < 32^j := by positivity
  unfold offset
  omega

theorem offset_lt (i : Slot j) (k : Slot h) (hj : j < h) : offset i < offset k := by
  have ht : 32^(j+1) ≤ 32^h := Nat.pow_le_pow_right (by decide) hj
  rw [pow_succ] at ht
  have := (offset_bounds i).2
  have := (offset_bounds k).1
  omega

theorem offset_eq {i : Slot j} {k : Slot h} (hj : Fits n j) (hh : Fits n h)
    (he : (offset i : ZMod n) = offset k) : offset i = offset k := by
  have hi : offset i < n := (Nat.lt_of_succ_lt (offset_bounds i).2).trans_le hj
  have hk : offset k < n := (Nat.lt_of_succ_lt (offset_bounds k).2).trans_le hh
  have := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hk] at this

variable (z : Ends n)

/-- Side b starts in an xy plane if b is false and in a zy plane otherwise.
The other orientation at this index is reserved for arrival. -/
def base (x : Vertex n) (b : Bool) : ZMod n := if b then x.1 else x.2.2

def lane (b t : Bool) (i : Slot j) : Layer n :=
  let u := if t then !b else b
  (u, base (z b) u + offset i)

def band (t : Bool) (i : Slot j) : Set (Index n) :=
  {w | w.2 = lane z w.1 t i}

def used (j : ℕ) : Set (Index n) :=
  {w | (∃ r < j, ∃ i : Slot r, w ∈ band z false i) ∨
       (∃ r ≤ j, ∃ i : Slot r, w ∈ band z true i)}

theorem band_pair (t : Bool) (i : Slot j) :
    band z t i = {(false,lane z false t i)} ∪ {(true,lane z true t i)} := by
  ext ⟨b,l⟩
  cases b <;> simp [band]

theorem lane_inj (hj : Fits n j) (b t : Bool) : Function.Injective (lane z b t (j := j)) := by
  intro i k e
  have h' := congrArg Prod.snd e
  simp only [lane,add_right_inj] at h'
  have := offset_eq hj hj h'
  unfold offset at this
  exact Fin.ext (by omega)

theorem band_disjoint (hj : Fits n j) (t : Bool) :
    Pairwise fun i k : Slot j => Disjoint (band z t i) (band z t k) := by
  intro i k hne
  exact Set.disjoint_left.mpr fun w h1 h2 =>
    hne (lane_inj z hj w.1 t (Eq.trans (Eq.symm h1) h2))

theorem band_eq {t u : Bool} {i : Slot j} {k : Slot h} {w : Index n}
    (hj : Fits n j) (hh : Fits n h) (hi : w ∈ band z t i) (hk : w ∈ band z u k) :
    t = u ∧ j = h := by
  have he : lane z w.1 t i = lane z w.1 u k := Eq.trans (Eq.symm hi) hk
  have ht : t = u := by
    have he' := congrArg Prod.fst he
    cases t <;> cases u <;> simp [lane] at he' ⊢
  subst u
  have hy := congrArg Prod.snd he
  simp only [lane,add_right_inj] at hy
  have hv := offset_eq hj hh hy
  exact ⟨rfl, le_antisymm (le_of_not_gt fun h => (offset_lt k i h).ne hv.symm)
    (le_of_not_gt fun h => (offset_lt i k h).ne hv)⟩

theorem fresh (hj : Fits n j) : Disjoint (used z j) (⋃ i : Slot j, band z false i) := by
  refine Set.disjoint_iUnion_right.mpr fun i => Set.disjoint_left.mpr fun w hw hi => ?_
  rcases hw with ⟨r,hr,k,hk⟩|⟨r,hr,k,hk⟩
  · exact hr.ne (band_eq z (hj.down hr.le) hj hk hi).2
  · exact (Ne.symm Bool.false_ne_true) (band_eq z (hj.down hr) hj hk hi).1

theorem arrive_fresh (hj : Fits n (j+1)) :
    Disjoint (used z j ∪ ⋃ i : Slot j, band z false i)
      (⋃ i : Slot (j+1), band z true i) := by
  refine Set.disjoint_iUnion_right.mpr fun i => Set.disjoint_left.mpr fun w hw hi => ?_
  rcases hw with (⟨r,hr,k,hk⟩|⟨r,hr,k,hk⟩)|hw
  · exact Bool.false_ne_true (band_eq z (hj.down (by omega)) hj hk hi).1
  · exact (show r ≠ j + 1 by omega) (band_eq z (hj.down (by omega)) hj hk hi).2
  · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hw
    exact Bool.false_ne_true (band_eq z (hj.down (by omega)) hj hk hi).1

theorem used_next (j : ℕ) :
    ((used z j ∪ ⋃ i : Slot j, band z false i) ∪ ⋃ i : Slot (j+1), band z true i) ⊆
      used z (j+1) := by
  rintro w ((h|h)|h)
  · rcases h with ⟨r,hr,k,hk⟩|⟨r,hr,k,hk⟩
    · exact .inl ⟨r,by omega,k,hk⟩
    · exact .inr ⟨r,by omega,k,hk⟩
  · exact .inl ⟨j,by omega,Set.mem_iUnion.mp h⟩
  · exact .inr ⟨j+1,le_rfl,Set.mem_iUnion.mp h⟩

end Bulk.Relay
