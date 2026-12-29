module

public import Bulk.BeaconFine

/-! # The complete sample of protected, strongly good legs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}
    {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j}


abbrev Arms (n j : ℕ) := Fin n → Fin (j+1) → Space

def robust (X : Par) (σ : Finset (Fin n)) (P Q : Arms n j) (B : Place n) :=
  σ.filter fun i => IsStrong X.v X.L X.h X.m X.s X.r₀ (X.ν/2) P Q B i ∧
    IsCapped X.L X.s X.K (fun i => P i 0) B σ i

lemma mem_vertex {P Q : Arms n j} {i : Fin n} (hi : i ∈ robust X σ P Q B) :
    ∃ x, i ∈ strong X P Q B σ x := by
  let z := boxOf X.L X.N (P i 0)
  have hz : z = vertexBox (z 0,z 1,z 2) := by
    funext l
    fin_cases l <;> rfl
  exact ⟨_,mem_strong.mpr ⟨(Finset.mem_filter.mp hi).1,hz,(Finset.mem_filter.mp hi).2⟩⟩

lemma robust_meas {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → Arms n j} {B : Ω → Place n}
    (hv : Measurable X.v) (σ : Finset (Fin n)) (hp : Measurable P) (hq : Measurable Q)
    (hb : Measurable B) :
    Measurable fun x => ((robust X σ (P x) (Q x) (B x)).card:ℝ≥0∞) := by
  apply (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
  unfold robust
  refine measurable_card_filter (γ := Ω) σ fun i => ?_
  exact (GridLower.measurableSet_isStrong hv _ _ _ _ _ _ i hp hq hb).inter
    (GridLower.measurableSet_isCapped _ _ _ σ i (A:=fun x i => P x i 0) (by fun_prop) hb)

variable [NeZero X.N] {θ : Frozen n j G} {ξ : G → (Fin j → Space) × (Fin j → Space)}

omit [NeZero X.N] in
lemma robust_subset (h : Scales X H j) (hg : surv X σ A B y (join G θ ξ) = G) :
    robust X σ (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ)) B ⊆ G := by
  intro i hi
  obtain ⟨x,hx⟩ := mem_vertex hi
  rw [← hg]
  exact strongMarked_subset_survivors h.step.le x hx

lemma robust_admit (h : Scales X H j) (hν : 0 ≤ X.ν) (hg : surv X σ A B y (join G θ ξ) = G)
    (ht : T ⊆ G) {i : Fin n} (hi : i ∈ robust X σ (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ)) B)
    (hn : i ∉ T) : i ∈ admitted X G T A B y (outer G θ) := by
  obtain ⟨x,hx⟩ := mem_vertex hi
  have hs := strong_mem_suppliers h (NeZero.pos _) hν ht (robust_subset h hg hi) hn hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp hs).2.2⟩

end Bulk.Turn.Beacon
