module

public import Bulk.TurnTest

/-! # The anchor counts and the frozen complement under a rematching -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}


variable {e : Perm (Fin n)}

def still (e : Perm (Fin n)) (G : Finset (Fin n)) := ∀ i ∉ G, e i = i

lemma still.restrict (he : still e G) (hs : G ⊆ σ) : still e σ :=
  fun i hi => he i (fun h => hi (hs h))

lemma still.mem (he : still e G) (i : Fin n) : e i ∈ G ↔ i ∈ G := by
  constructor
  · intro h
    by_contra hn
    rw [he i hn] at h
    exact hn h
  · intro h
    by_contra hn
    have hh := e.injective (he (e i) hn)
    rw [hh] at hn
    exact hn h

def countEnd (L s : ℝ) (σ : Finset (Fin n)) (B : Fin n → Space) (x : Space) :=
  (σ.filter fun k => torusNorm L (x - B k) ≤ 50*s).card

lemma countEnd_comp (he : still e σ) (L s : ℝ) (B : Fin n → Space) (x : Space) :
    countEnd L s σ (B ∘ e) x = countEnd L s σ B x := by
  exact Finset.card_equiv e (fun i => by simp [he.mem])

def solitary (L r : ℝ) (B : Fin n → Space) (i : Fin n) :=
  ∀ j, j ≠ i → r < torusNorm L (B i - B j)

lemma solitary_comp (L r : ℝ) (B : Fin n → Space) (e : Perm (Fin n)) (i : Fin n) :
    solitary L r (B ∘ e) i ↔ solitary L r B (e i) := by
  constructor
  · intro h k hk
    obtain ⟨j,rfl⟩ := e.surjective k
    exact h j (fun h => hk (congrArg e h))
  · exact fun h j hj => h _ (fun hh => hj (e.injective hh))

lemma Good.anchor (h : Good X H j) (i : Fin n) :
    AnchorOK X.L X.s X.r₀ X.K A B σ i ↔
      (countEnd X.L X.s σ A (A i) ≤ X.K ∧ solitary X.L X.r₀ A i) ∧
      (countEnd X.L X.s σ B (B i) ≤ X.K ∧ solitary X.L X.r₀ B i) :=
  ⟨fun ha => ⟨⟨ha.1.1,fun k hk => (ha.2 k hk).1⟩,ha.1.2,fun k hk => (ha.2 k hk).2⟩,
    fun ha => ⟨⟨ha.1.1,ha.2.1⟩,fun k hk => ⟨ha.1.2 k hk,ha.2.2 k hk⟩⟩⟩

lemma Good.closed (h : Good X H j) (he : still e G) (hs : G ⊆ σ)
    (P Q : Fin n → Fin (j+1) → Space) :
    Survive.IsClosed X.v X.L X.h X.m X.s X.r₀ X.K P Q (B ∘ e) σ G ↔
      Survive.IsClosed X.v X.L X.h X.m X.s X.r₀ X.K P Q B σ G := by
  have hh (i) (hi : i ∉ G) (O : Finset (Fin n)) :
      Survive.Legal X.v X.L X.h X.m X.s X.r₀ X.K P Q (B ∘ e) σ O i ↔
      Survive.Legal X.v X.L X.h X.m X.s X.r₀ X.K P Q B σ O i := by
    have h1 : AnchorOK X.L X.s X.r₀ X.K (fun i => P i 0) (B ∘ e) σ i ↔
        AnchorOK X.L X.s X.r₀ X.K (fun i => P i 0) B σ i := by
      rw [h.anchor,h.anchor,countEnd_comp (he.restrict hs),solitary_comp,Function.comp_apply,he _ hi]
    have h2 : PassesTests X.v X.L X.h X.m X.s X.r₀ P Q (B ∘ e) O i (Q i 0) ↔
        PassesTests X.v X.L X.h X.m X.s X.r₀ P Q B O i (Q i 0) := by
      rw [passesTests_iff,passesTests_iff,Function.comp_apply,he _ hi]
    exact ⟨fun a => ⟨h1.mp a.anchor,a.conf,h2.mp a.tests⟩,
      fun a => ⟨h1.mpr a.anchor,a.conf,h2.mpr a.tests⟩⟩
  unfold Survive.IsClosed
  refine forall_congr' fun E => not_congr (and_congr_right fun ht =>
    and_congr_right fun _ => and_congr ?_ Iff.rfl)
  exact forall₂_congr fun i hi => hh i (Finset.mem_sdiff.mp (ht hi)).2 _

lemma Good.outside (h : Good X H j) (he : still e G) :
    OutsideOK X σ G A (B ∘ e) y ω ↔ OutsideOK X σ G A B y ω := by
  unfold OutsideOK
  refine and_congr_right fun hs => and_congr ?_ (h.closed he hs _ _)
  simp only [h.anchor,countEnd_comp (he.restrict hs),solitary_comp, Function.comp_apply]
  constructor
  · intro hh i hi
    have h1 := (hh i hi).1
    have h2 := (hh (e.symm i) ((he.mem _).mp (by simpa using hi))).2
    exact ⟨h1,by simpa using h2⟩
  · intro hh i hi
    exact ⟨(hh i hi).1,(hh _ ((he.mem i).mpr hi)).2⟩

end Bulk.Turn
