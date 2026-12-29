module

public import Bulk.DialEntries
public import Bulk.DialSupply

/-! # Charging the simultaneous loss of otherwise available vertices -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dial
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
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {F : Fit ha v C R L h r s A H}


def erase (g : ℕ) [NeZero g] (J : Point → Prop) :=
  univ.filter fun w : Vertex g => J (Rail.index w)

lemma subset (I : Finset (Vertex g)) : I.image Rail.index ⊆ region g 1 := by
  intro z hz
  obtain ⟨w,_,rfl⟩ := mem_image.mp hz
  exact index_mem w

lemma Grid.bill (hG : Grid g L B P) (F : Loose ha v C R L h r s A H b q D) (l c : ℕ)
    (he : Lane.Valid L h r s H b D k E G U₁ U₂ σ) (π : Perm (Fin n))
    (I : Finset (Vertex g))
    (hi : ∀ w ∈ I, w ∉ erase g (Lane.short c (pool L B (Avenue.center P) G U₁ U₂ π))) :
    (∑ S : Finset G, if ∀ w ∈ I, Drop c (pool L B (Avenue.center P) G U₁ U₂ π) S (Rail.index w)
      then Rail.total (board F.toFit q B P g l E G S U₁ U₂ σ) π else 0) ≤
        (fine c q)^I.card * Lane.mass ha v L h r s H l E G U₁ U₂ σ π := by
  have hd : due (fine c q) (Lane.short c (pool L B (Avenue.center P) G U₁ U₂ π))
      (I.image Rail.index) = (fine c q)^I.card := by
    rw [due,prod_image Rail.index_inj.injOn,← prod_const]
    exact prod_congr rfl fun w hw => ite_eq_right
      (fun h => hi w hw (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hh := Lane.bill F l c he π (hG.sites le_rfl) (subset I)
  simp only [hd,forall_mem_image] at hh
  simp only [total]
  exact hh

omit [NeZero g] in
lemma finite (F : Loose ha v C R L h r s A H b q D) (l : ℕ)
    (he : Lane.Valid L h r s H b D k E G U₁ U₂ σ) (π : Perm (Fin n)) :
    Lane.mass ha v L h r s H l E G U₁ U₂ σ π ≠ ∞ := by
  rw [← (book F l he π).1]
  refine ENNReal.sum_ne_top.mpr fun S _ => ?_
  rw [piece]
  split
  · exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => F.toFit.fin l _ _ _) ENNReal.ofReal_ne_top
  exact ENNReal.zero_ne_top

end Bulk.Dial
