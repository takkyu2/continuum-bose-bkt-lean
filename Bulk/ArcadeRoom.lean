module

public import Bulk.ArcadeCover
public import Bulk.YardValid

/-! # Separation and degree estimates before and after a single change -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Arcade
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
open Dial
variable {D₁ κ₀ : ℝ}


def Apart (L b : ℝ) (Y : Fin n → Space) (G : Finset (Fin n)) :=
  ∀ i ∈ G, ∀ w ∈ G, i ≠ w → b ≤ torusNorm L (Y w-Y i)

def Clear (L b : ℝ) (z : Space) (Y : Fin n → Space) :=
  ∀ i, b ≤ torusNorm L (z-Y i)

structure Room (L r b D : ℝ) (G : Finset (Fin n)) (X Y : Fin n → Space)
    (σ : Perm (Fin n)) : Prop where
  start : Apart L b X G
  stop : ∀ π, Agree G σ π → Apart L b (Y ∘ π) G
  count : ∀ π, Agree G σ π → Crowd L r D (Y ∘ π) G

lemma room {Z : Paths (spare σ k G).card j} {Q : Paths n j}
    (a₁ : View k W G σ U₁ U₂ Z π Q) (hg : Admit L h r s H b D k W π Q G) :
    Room L r (b/3) D G U₁ U₂ σ := by
  constructor
  · intro i hi w hw hne
    rw [← a₁.origin _ hi,← a₁.origin _ hw]
    exact (hg _ hi).light.2.1 _ (hg _ hw).light.1 hne
  · intro τ ht i hi w hw hne
    have a₂ := a₁.rewire ht
    have e := a₁.echo a₂
    have hl j (hj : j ∈ G) : Road.Light L r b D τ Q (k+1) W j :=
      e.light (hg _ hj).light (hg _ (e.fixes.take hj)).light
    rw [Function.comp_apply,Function.comp_apply,← a₂.dest _ hi,← a₂.dest _ hw]
    exact (hl _ hi).2.2.1 _ (hl _ hw).1 hne
  intro τ ht i hi
  have a₂ := a₁.rewire ht
  have e := a₁.echo a₂
  have hl j (hj : j ∈ G) : Road.Light L r b D τ Q (k+1) W j :=
    e.light (hg _ hj).light (hg _ (e.fixes.take hj)).light
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hl _ hi).2.2.2
  intro w hw
  obtain ⟨hw,h₁⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨(hl _ hw).1,by rw [a₂.dest _ hi,a₂.dest _ hw];exact h₁⟩

lemma Room.valid (hh : Room L r b D G U₁ U₂ σ) (hD : D ≤ D₁) :
    Lane.Valid L h r s H b D₁ k E G U₁ U₂ σ := by
  intro π ht
  refine ⟨ht.2,?_,?_,?_,?_⟩
  · intro i w hi he
    exact lt_of_not_ge fun hu => he ⟨hi,hu⟩
  · intro i w he
    exact hh.start _ i.property _ w.property (fun h => he.1 (Subtype.ext h))
  · intro i w he
    exact hh.stop _ ht.1 _ i.property _ w.property (fun h => he.1 (Subtype.ext h))
  intro i
  refine le_trans (Nat.cast_le.mpr ?_) ((hh.count _ ht.1 _ i.property).trans hD)
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro w hw
  exact mem_filter.mpr ⟨w.property,((SimpleGraph.mem_neighborFinset _ _ _).mp hw).2⟩

end Bulk.Arcade
