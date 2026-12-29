module

public import Bulk.RailMass

/-! # Equal weights for all compatible matchings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}


omit [NeZero k]

def Same (c : ι → Paint) (π σ : Perm ι) := ∀ i, c i = none → π i = σ i

def fiber (D : Board ι k) (π : Perm ι) (c : ι → Paint) (a : ι → Bool) :=
  univ.filter fun σ => Same c π σ ∧ Allow D σ c a

@[simp] lemma in_fiber : σ ∈ fiber D π c a ↔ Same c π σ ∧ Allow D σ c a := by
  simp [fiber]

lemma own (he : Allow D π c a) : π ∈ fiber D π c a :=
  in_fiber.mpr ⟨fun _ _ => rfl,he⟩

lemma same_fiber (h : Same c π σ) : fiber D π c a = fiber D σ c a := by
  ext τ
  simp only [in_fiber,Same]
  exact and_congr_left' ⟨fun g i hi => (h i hi).symm.trans (g i hi),
    fun g i hi => (h i hi).trans (g i hi)⟩

omit [DecidableEq ι] in
lemma Bounded.equal_mass (h : Bounded D r) (he : Allow D π c a)
    (hf : Allow D σ c b) (hg : Same c π σ) : mass D r π c a = mass D r σ c b := by
  have hs : D.back π = D.back σ := by
    apply D.same
    intro i hi
    apply hg
    cases hd : c i with
    | none => rfl
    | some _ => exact False.elim (hi (he _ _ hd).1)
  rw [h.factor,h.factor,hs]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  cases hd : c i with
  | none => rw [hg i hd,ticket,ticket]
  | some d => rw [h.equal (he _ _ hd),h.equal (hf _ _ hd)]

end Bulk.Rail
