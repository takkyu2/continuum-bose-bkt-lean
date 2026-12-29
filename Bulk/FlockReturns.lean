module

public import Bulk.WireRed
public import Bulk.WireUnique
public import Bulk.WireJoin

/-! # Following a marked edge to the next marked edge -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Wire Classical

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {π : Perm ι} {P : Finset ι} {x y z : ι} {d : J → ι} {σ : Perm J}

omit [Fintype ι] [DecidableEq ι] in
lemma origin (hy : y ∈ P) (hx : x ∈ P) (h : Red π P {x} z) (h' : Red π P {y} z) :
    x = y := by
  induction h with
  | start i hi =>
    obtain rfl := Finset.mem_singleton.mp hi
    rcases (red_step _ _ _ _).mp h' with he|he
    · exact Finset.mem_singleton.mp he
    exact False.elim (he.1 hx)
  | pass i hi _ ih =>
    rcases (red_step _ _ _ _).mp h' with he|he
    · exact False.elim (hi ((Finset.mem_singleton.mp he).symm ▸ hy))
    exact ih he.2

omit [Fintype ι] [DecidableEq ι] in
lemma red_link (h : Red π P {x} z) : π.SameCycle x z := by
  induction h with
  | start i hi =>
    rw [Perm.sameCycle_apply_right,Finset.mem_singleton.mp hi]
  | pass i _ _ ih => rwa [Perm.sameCycle_apply_right]

lemma next_pin (π : Perm ι) (hx : x ∈ P) : ∃ z ∈ P, Red π P {x} z := by
  by_contra! h
  have he := ink_sum π (Finset.singleton_subset_iff.mpr hx)
  unfold ink at he
  rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (h i hi))] at he
  simp at he

def pins (d : J → ι) := Finset.univ.image d

omit [Fintype ι] in
lemma on_pin (d : J → ι) (i : J) : d i ∈ pins d := Finset.mem_image_of_mem d (Finset.mem_univ _)

def Reads (π : Perm ι) (d : J → ι) (σ : Perm J) :=
  ∀ i, Red π (pins d) {d i} (d (σ i))

lemma order_exists (π : Perm ι) (hd : Function.Injective d) :
    ∃ σ : Perm J, Reads π d σ := by
  have h (i : J) : ∃ j, Red π (pins d) {d i} (d j) := by
    obtain ⟨z,hz,he⟩ := next_pin π (on_pin d i)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨j,he⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j hij
    have h1 := hf i
    rw [hij] at h1
    exact hd (origin (on_pin d j) (on_pin d i) h1 (hf j))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

omit [Fintype ι] in
lemma Reads.link (h : Reads π d σ) {i j : J} (he : σ.SameCycle i j) :
    π.SameCycle (d i) (d j) :=
  propagate he (p := fun k => π.SameCycle (d i) (d k)) .rfl
    fun k hk => hk.trans (red_link (h k))

lemma Reads.reflect (h : Reads π d σ) (hd : Function.Injective d)
    {i j : J} (he : π.SameCycle (d i) (d j)) : σ.SameCycle i j := by
  let B (z : ι) := ∃ k, σ.SameCycle i k ∧ Red π (pins d) {d k} z
  have hp {z k} (hz : Red π (pins d) {d k} (d z)) : k = σ.symm z := by
    have hh := h (σ.symm z)
    rw [σ.apply_symm_apply] at hh
    exact hd (origin (on_pin d _) (on_pin d _) hz hh)
  have h1 {z} (hz : B (d z)) : σ.SameCycle i z := by
    obtain ⟨k,hk,he⟩ := hz
    rw [hp he] at hk
    simpa using hk
  refine h1 (propagate he (p := B) ?_ ?_)
  · refine ⟨σ.symm i,by simp;exact .rfl,?_⟩
    simpa only [σ.apply_symm_apply] using h (σ.symm i)
  · rintro z ⟨k,hk,hz⟩
    by_cases h0 : z ∈ pins d
    · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h0
      exact ⟨l,h1 ⟨k,hk,hz⟩,.start _ (Finset.mem_singleton_self _)⟩
    exact ⟨k,hk,.pass _ h0 hz⟩

end Bulk.Flock
