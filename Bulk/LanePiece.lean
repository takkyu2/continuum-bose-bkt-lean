module

public import Bulk.LaneTable

/-! # Normalization does not discard illegal assignments -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lane
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
variable {Z : Finset Point} {O : Point → Space} {X Y : Fin n → Space} {S : Finset G}


def piece (F : Fit ha v C R L h r s A H) (q : ℝ) (l : ℕ) (E : Paths m j)
    (G : Finset (Fin n)) (S : Finset G) (X Y : Fin n → Space) (σ π : Perm (Fin n)) :=
  if Legal L h r s H k E G X Y σ π then
    term ha F.meas L F.step r l E (first G X) (last G Y π) (graph L r (last G Y π)) q S else 0

lemma base_eq (F : Fit ha v C R L h r s A H) (l : ℕ)
    (he : Legal L h r s H k E G X Y σ π) :
    (capMass h a)^G.card * ∏ i ∈ G, value ha v L h r s H l E (X i) (Y (π i)) =
      base ha v L h r l E (first G X) (last G Y π) := by
  rw [← prod_const,← prod_mul_distrib,base]
  symm
  refine prod_bij (fun i _ => i.val) (fun i _ => i.property)
    (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w,hw⟩,mem_univ _,rfl⟩) ?_
  exact fun i _ => (restore ha v F.step l (he.2 i)).symm

lemma exact_mass (F : Fit ha v C R L h r s A H) (q B : ℝ) (l : ℕ) (E : Paths m j)
    (Z : Finset Point) (O : Point → Space) (S : Finset G)
    (X Y : Fin n → Space) (σ π : Perm (Fin n)) :
    (table F q B l E Z O G S X Y σ).total π = piece F q l E G S X Y σ π := by
  simp only [Table.total,table,prod_ite_mem,univ_inter,back,piece]
  by_cases he : Legal L h r s H k E G X Y σ π
  · rw [ite_eq_left he,ite_eq_left he.1,
      masked F (X:=first G X) (Y:=last G Y π) he.2,
      mul_right_comm,base_eq F l he,term]
  rw [ite_eq_right he]
  by_cases hg : Agree G σ π
  · have hb : ¬ ∀ i : G, Link L h r s H (k+1) E (X i) (Y (π i)) := fun hw => he ⟨hg,hw⟩
    obtain ⟨u,hu⟩ := not_forall.mp hb
    rw [prod_eq_zero u.property (by rw [value,ite_eq_right hu]),mul_zero]
  rw [ite_eq_right hg,zero_mul]

end Bulk.Lane
