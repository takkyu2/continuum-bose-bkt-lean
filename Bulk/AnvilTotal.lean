module

public import Bulk.AnvilBound
public import Bulk.AnvilBook

/-! # Exact mass and finiteness of the admissible boards -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Anvil
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
open Dial
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {ξ : ℝ} {V₁ V₂ : Finset Space}
    {F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q}


lemma product (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ)
    (he : Kiln.Rows L h r s H b D (k+1) E V₁ V₂ (first G U₁) (last G U₂ π)) :
    (capMass h a)^G.card * ∏ i ∈ G, entry ha v L h r s H b D ε l E V₁ V₂ (U₁ i) (U₂ (π i)) =
      Kiln.product ha v L h r ε l E V₁ V₂ (first G U₁) (last G U₂ π) := by
  rw [← prod_const,← prod_mul_distrib,Kiln.product]
  symm
  refine prod_bij (fun i _ => i.val) (fun i _ => i.property)
    (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w,hw⟩,mem_univ _,rfl⟩) ?_
  exact fun i _ => (restore F l (he.pair i)).symm

lemma total (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (B P : ℝ) (g l : ℕ) [NeZero g]
    (hv : Valid L h r s H b D k E V₁ V₂ G U₁ U₂ σ) (S : Finset G) (π : Perm (Fin n)) :
    Rail.total (form F B P g l E V₁ V₂ G S U₁ U₂ σ) π = part F l E V₁ V₂ G S U₁ U₂ σ π := by
  simp only [Rail.total,form,prod_ite_mem,univ_inter,back,part]
  by_cases he : Legal L h r s H k E G U₁ U₂ σ π
  · rw [ite_eq_left he,ite_eq_left he.1,
      masked F (hv π he),mul_right_comm,product F l (hv π he),Kiln.piece]
  rw [ite_eq_right he]
  by_cases hg : Agree G σ π
  · have hb : ¬ ∀ i : G, Link L h r s H (k+1) E (U₁ i) (U₂ (π i)) := fun hw => he ⟨hg,hw⟩
    obtain ⟨u,hu⟩ := not_forall.mp hb
    rw [prod_eq_zero u.property (by
      rw [entry,ite_eq_right (fun he => hu he.toLink),Lane.value,ite_eq_right hu]),mul_zero]
  rw [ite_eq_right hg,zero_mul]

lemma finite (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ)
    (he : Valid L h r s H b D k E V₁ V₂ G U₁ U₂ σ) (π : Perm (Fin n)) :
    mass ha v L h r s H ε l E V₁ V₂ G U₁ U₂ σ π ≠ ∞ := by
  rw [← (book F l he π).1]
  refine ENNReal.sum_ne_top.mpr fun S _ => ?_
  rw [part]
  split
  · rw [Kiln.piece,Kiln.product]
    exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ =>
      Kiln.fin F.toFit ε l E V₁ V₂ _ _) ENNReal.ofReal_ne_top
  exact ENNReal.zero_ne_top

end Bulk.Anvil
