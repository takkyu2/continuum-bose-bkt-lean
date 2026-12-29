module

public import Bulk.TurnMatrix
public import Bulk.TurnInvariant

/-! # The table for one set of surviving arms at fixed spectators -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}


def matrix (h : Good X H j) (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (σ S₁ S₂ : Finset (Fin n)) (A B y : Fin n → Space) (ω : Inner (Fin n) j) :
    Table (Fin n) where
  cell i := home X.s (A i)
  startOK i := i ∈ G \ (S₁ ∪ S₂) ∧
    ∀ d, accepts X G (S₁ ∪ S₂) A y ω i (target (home X.s (A i)) d)
  endOK z k := reaches X G y ω (B k) z
  val i k := if i ∈ G \ (S₁ ∪ S₂) then single X G (S₁ ∪ S₂) A y ω i (B k) else 1
  back π := weight X U σ G S₁ S₂ A (B ∘ π) y ω
  invariant _π _τ he := h.back hU (fun i hi => he i fun ha => hi ha.1)

variable (h : Good X H j) (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)

lemma matrix_bound : (matrix h hU σ S₁ S₂ A B y ω).Bounded (fraction X) := by
  refine ⟨h.pos,min_le_right _ _,?_,?_⟩
  · intro i k
    simp only [matrix]
    split
    · exact h.single_le _ _
    exact le_rfl
  · intro i k d he
    simp only [Table.Eligible,matrix] at he
    simp only [matrix,ite_eq_left he.1.1]
    exact h.single_ge i _ (he.1.2 d) he.2

lemma matrix_eq (π : Perm (Fin n)) :
    (matrix h hU σ S₁ S₂ A B y ω).total π =
      weight X U σ G S₁ S₂ A (B ∘ π) y ω *
        ∏ i ∈ G \ (S₁ ∪ S₂), ∫⁻ z, law X G (S₁ ∪ S₂) A (B ∘ π) y ω i z := by
  simp only [Table.total,matrix,Finset.prod_ite_mem,Finset.univ_inter]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  rw [law_end h (B := B ∘ π) i]
  rfl

lemma Good.cover_four (hg : Good X H j) (hv : Measurable X.v)
    {i : Fin n} (ha : A i ∈ cell X.L) (hs : Supplied X G T A B y ω i) (d : Way) :
    accepts X G T A y ω i (target (home X.s (A i)) d) ∧
      reaches X G y ω (B i) (target (home X.s (A i)) d) := by
  refine hg.cover_both (T := T) hv i _ ?_
  obtain ⟨e,t,he⟩ := step_eq (home X.s (A i)) d
  rw [he,home_sq hg.side ha]
  exact hs e t

variable [NeZero X.N] {b k : ℕ}

lemma matrix_supply (hv : Measurable X.v) (ha : ∀ i, A i ∈ cell X.L)
    (hk : b^k ≤ X.N) (π : Perm (Fin n)) (z : Point) (hz : z ∈ region b k)
    (hn : embed X.N z ∉ flag X G (S₁ ∪ S₂) A (B ∘ π) y ω) :
    (matrix h hU σ S₁ S₂ A B y ω).Supply (4*X.M₁) π z := by
  have hc : 4 * X.M₁ ≤ (suppliers X G (S₁ ∪ S₂) A (B ∘ π) y ω (embed X.N z)).card :=
    le_of_not_gt fun he => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  obtain ⟨I,hI,hc⟩ := Finset.exists_subset_card_eq hc
  refine ⟨I,?_,hc,?_⟩
  · intro i hi
    have ht := (Finset.mem_filter.mp (hI hi)).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,home_is h.side (ha i) hk hz ht⟩
  · intro i hi d
    obtain ⟨ht,_,he⟩ := Finset.mem_filter.mp (hI hi)
    have h1 := h.cover_four hv (ha i) he
    exact ⟨⟨ht,fun u => (h1 u).1⟩,(h1 d).2⟩

end Bulk.Turn
