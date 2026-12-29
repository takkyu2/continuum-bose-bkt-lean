module

public import Bulk.FlockUniform
public import Bulk.NetPeak

/-! # A prescribed family of disjoint pairs of marked points -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Wire Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} {π : Perm ι}
    {I H : Fin r → ι} {S T : Finset ι}

def apart (π : Perm ι) (I : Fin r → ι) := ∀ i j, i ≠ j → ¬π.SameCycle (I i) (I j)

def pairs (I H : Fin r → ι) (π : Perm ι) :=
  apart π I ∧ ∀ i, π.SameCycle (I i) (H i)

abbrev Twins (r : ℕ) := Fin r × Bool

def flip (r : ℕ) : Perm (Twins r) :=
  let f := fun z : Twins r => (z.1,!z.2)
  ⟨f,f,fun z => by simp [f],fun z => by simp [f]⟩

def odds (r : ℕ) := (Fintype.card (Perm (Twins r)) : ℝ)⁻¹

lemma odds_pos (r : ℕ) : 0 < odds r := by unfold odds; positivity

lemma odds_le (r : ℕ) : odds r ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  exact_mod_cast (show 0 < Fintype.card (Perm (Twins r)) from Fintype.card_pos)

variable {V : Type*} {v : ι → V} {w : Perm ι → ℝ}

theorem pairing (hw : UniformAt v w) (hu : UnitLaw w)
    (d : Twins r → ι) (hd : Function.Injective d) (he : ∀ i j, v (d i) = v (d j))
    (hI : ∀ i, d (i,false) = I i) (hH : ∀ i, d (i,true) = H i) :
    odds r ≤ chance w (pairs I H) := by
  rw [odds,← uniform_reads hw hu hd he (flip r)]
  refine hu.chance_mono fun π hp => ⟨?_,?_⟩
  · intro i j hne hh
    rw [← hI,← hI] at hh
    have h1 := Reads.reflect hp hd hh
    exact hne (propagate h1 (p := fun z => i = z.1) rfl fun _ h => h)
  · intro i
    rw [← hI,← hH]
    exact red_link (hp (i,false))

end Bulk.Flock
