module

public import Bulk.HalfClass

/-! # Changing the successor of a label splits its local cycle at every possible rank -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Half

open Wire
open BoseGas2D.Gas (orbit)
open BoseGas2D.Gas.Tag (mem)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j k : ι} {π : Perm ι}

lemma away (h : i ≠ j) (hj : π.SameCycle i j) :
    ¬(π * swap i j).SameCycle i j := fun e => (toggle π h).mp e hj

lemma cut_sub (hj : π.SameCycle i j) {x : ι}
    (hx : (π * swap i j).SameCycle i x) : π.SameCycle i x := by
  refine propagate (p:=π.SameCycle i) hx .rfl fun y hy => ?_
  rw [Perm.mul_apply,Perm.sameCycle_apply_right]
  by_cases hu : y = i
  · rwa [hu,swap_apply_left]
  by_cases hv : y = j
  · rw [hv,swap_apply_right]
  rw [swap_apply_of_ne_of_ne hu hv]
  exact hy

lemma cut_inside (h : i ≠ k) (hk : π.SameCycle i k)
    (hj : (π * swap i j).SameCycle i k) {x : ι}
    (hx : (π * swap i k).SameCycle i x) : (π * swap i j).SameCycle i x := by
  let p y := (π * swap i k).SameCycle i y ∧ (π * swap i j).SameCycle i y
  suffices p x from this.2
  refine propagate (p:=p) hx ⟨.rfl,.rfl⟩ fun y hy => ⟨by
    rw [Perm.sameCycle_apply_right]
    exact hy.1,?_⟩
  have h₁ : y ≠ k := fun e => away h hk (e ▸ hy.1)
  have h₂ : (π * swap i j).SameCycle i (swap i k y) := by
    by_cases e : y = i
    · rwa [e,swap_apply_left]
    rw [swap_apply_of_ne_of_ne e h₁]
    exact hy.2
  have hu : (π * swap i j).SameCycle i ((π * swap i j) (swap i k y)) :=
    Perm.sameCycle_apply_right.mpr h₂
  by_cases e : swap i k y = j
  · rw [Perm.mul_apply,e]
    simpa using (show (π * swap i j).SameCycle i ((π * swap i j) i) by
      rw [Perm.sameCycle_apply_right])
  have he : swap i k y ≠ i := by
    intro h₀
    exact h₁ ((swap i k).injective (h₀.trans (swap_apply_right i k).symm))
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne he e] at hu
  exact hu

lemma cut_order (h : i ≠ j) (hj : π.SameCycle i j)
    (hjk : j ≠ k) :
    (π * swap i j).SameCycle i k ∨ (π * swap i k).SameCycle i j := by
  by_contra! hc
  let σ := π * swap i j
  let τ := π * swap i k
  have hstart : σ.SameCycle (π j) i := by
    rw [show π j = σ i by simp [σ],Perm.sameCycle_apply_left]
  have hx : ¬τ.SameCycle i (π j) := by
    rw [show π j = τ j by simp [τ,swap_apply_of_ne_of_ne h.symm hjk],
      Perm.sameCycle_apply_right]
    exact hc.2
  let p y := σ.SameCycle i y ∧ ¬τ.SameCycle i y
  suffices p i from this.2 .rfl
  refine propagate (p:=p) hstart ⟨hstart.symm,hx⟩ fun y hy => ⟨by
    rw [Perm.sameCycle_apply_right]
    exact hy.1,?_⟩
  have hu : y ≠ i := fun e => hy.2 (e.symm ▸ (show τ.SameCycle i i from .rfl))
  have hv : y ≠ j := by intro e; subst y; exact away h hj hy.1
  have hw : y ≠ k := fun e => hc.1 (e ▸ hy.1)
  rw [show σ y = τ y by simp [σ,τ,swap_apply_of_ne_of_ne hu hv,swap_apply_of_ne_of_ne hu hw],
    Perm.sameCycle_apply_right]
  exact hy.2

def localSet (S : Finset ι) (π : Perm ι) (i : ι) := S ∩ orbit π i

lemma local_mem {S : Finset ι} : j ∈ localSet S π i ↔ j ∈ S ∧ π.SameCycle i j := by
  rw [localSet,mem_inter,mem]

lemma cut_lt {S : Finset ι} (hk : k ∈ localSet S π i) (h : i ≠ k)
    (hj : (π * swap i j).SameCycle i k) :
    (localSet S (π * swap i k) i).card < (localSet S (π * swap i j) i).card := by
  obtain ⟨hs,hc⟩ := local_mem.mp hk
  exact card_lt_card ⟨fun x hx => local_mem.mpr ⟨(local_mem.mp hx).1,
    cut_inside h hc hj (local_mem.mp hx).2⟩,fun e =>
      away h hc (local_mem.mp (e (local_mem.mpr ⟨hs,hj⟩))).2⟩

lemma cut_lengths {S : Finset ι} (hi : i ∈ S) (π : Perm ι) (g : ℕ → ℝ) :
    ∑ j ∈ (localSet S π i).erase i, g (localSet S (π * swap i j) i).card =
      ∑ l ∈ Ico 1 (localSet S π i).card, g l := by
  let f j := (localSet S (π * swap i j) i).card
  let A := (localSet S π i).erase i
  have hm (j : ι) (hj : j ∈ A) : i ≠ j ∧ j ∈ localSet S π i :=
    ⟨(mem_erase.mp hj).1.symm,(mem_erase.mp hj).2⟩
  have hf : Set.InjOn f A := by
    intro j hj k hk he
    by_contra h
    rcases cut_order (hm j hj).1 (local_mem.mp (hm j hj).2).2 h with h'|h'
    · exact (cut_lt (hm k hk).2 (hm k hk).1 h').ne he.symm
    · exact (cut_lt (hm j hj).2 (hm j hj).1 h').ne he
  have he : A.image f = Ico 1 (localSet S π i).card := by
    apply eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
      obtain ⟨hne,hh⟩ := hm j hj
      obtain ⟨_,hc⟩ := local_mem.mp hh
      exact mem_Ico.mpr ⟨card_pos.mpr ⟨i,local_mem.mpr ⟨hi,.rfl⟩⟩,
        card_lt_card ⟨fun a ha => local_mem.mpr ⟨(local_mem.mp ha).1,
          cut_sub hc (local_mem.mp ha).2⟩,fun e => away hne hc (local_mem.mp (e hh)).2⟩⟩
    rw [card_image_of_injOn hf,Nat.card_Ico,show A.card = (localSet S π i).card - 1 from
      card_erase_of_mem (local_mem.mpr ⟨hi,.rfl⟩)]
  rw [← he,sum_image hf]

end Bulk.Half
