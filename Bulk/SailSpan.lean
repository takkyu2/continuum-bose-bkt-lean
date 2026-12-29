module

public import Bulk.TidePhysical
public import Bulk.WireAcyclic
public import Bulk.BeaconMarks

/-! # A start followed by k zero bits in a real permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

def path (π : Perm ι) (i : ι) (r : ℕ) := (π^r) i

@[simp] lemma zero (π : Perm ι) (i : ι) : path π i 0 = i := by simp [path]

lemma step (π : Perm ι) (i : ι) (r : ℕ) : path π i (r+1) = π (path π i r) := by
  simp [path,pow_succ']

lemma add (π : Perm ι) (i : ι) (r s : ℕ) :
    path π i (r+s) = path π (path π i r) s := by
  simp [path,add_comm r s,pow_add]

lemma short_of_return (hr : 0 < r) (he : path π i r = i) : (orbit π i).card ≤ r := by
  let U := (Finset.range r).image (path π i)
  have hs : orbit π i ⊆ U := by
    intro j hj
    have hc : π.SameCycle i j := (BoseGas2D.Gas.Tag.mem _ _ _).mp hj
    refine propagate hc (p:=fun l => l ∈ U) (mem_image.mpr ⟨0,mem_range.mpr hr,zero π i⟩) ?_
    intro l hl
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
    rw [← step]
    have hx := mem_range.mp ha
    rcases (show a+1 ≤ r by omega).eq_or_lt with h|h
    · rw [h,he];exact mem_image.mpr ⟨0,mem_range.mpr hr,zero π i⟩
    exact mem_image.mpr ⟨a+1,mem_range.mpr h,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_range r).le)

def Window (π : Perm ι) (k : ℕ) (i j : ι) :=
  ∃ r : ℕ, r ≤ k ∧ path π i r = j

def Start (π : Perm ι) (k : ℕ) (U : Finset ι) (i : ι) :=
  i ∈ U ∧ ∀ r : ℕ, 0 < r → r ≤ k → path π i r ∉ U

def starts (π : Perm ι) (k : ℕ) (U : Finset ι) := U.filter (Start π k U)

@[simp] lemma mem_starts : i ∈ starts π k U ↔ Start π k U i :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩

lemma distinct (hi : Start π k U i) (hj : Start π k U j)
    (hr : r ≤ k) (hs : s ≤ k) (he : path π i r = path π j s) :
    i = j ∧ r = s := by
  have ht {i j : ι} {r s : ℕ} (hi : Start π k U i) (hj : Start π k U j) (hr : r ≤ k)
      (he : path π i r = path π j s) (h : s < r) : False := by
    rw [← Nat.sub_add_cancel h.le,add] at he
    have hx : path π i (r-s) = j := (π^s).injective he
    exact hi.2 (r-s) (by omega) (by omega) (hx.symm ▸ hj.1)
  have : r = s := le_antisymm (le_of_not_gt (ht hi hj hr he)) (le_of_not_gt (ht hj hi hs he.symm))
  subst s
  exact ⟨(π^r).injective he,rfl⟩

end Bulk.Sail
