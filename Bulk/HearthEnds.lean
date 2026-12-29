module

public import Bulk.HearthCrowd

/-! # Separation and local multiplicity for the full selected set -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Hearth
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
open Gate (start)
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
variable {X Y : Fin n → Space} {Z : Paths (Yard.spare σ k G).card j}
open Yard
variable {V₁ V₂ : Finset Space} {ξ : ℝ} {O : Finset (Fin n)}


lemma crowd (hg : Admit L h r s H b D k W π P I) :
    Arcade.Crowd L r D (stop π P (k+1)) I := by
  intro i hi
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hg _ hi).light.2.2.2
  intro w hw
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hg.sub hw,he⟩

lemma fences (F : Fit ha v C R L h r s A H) (hr : r ≤ L) (hd : 0 ≤ D)
    (hg : Admit L h r s H b D k W π P I) (hi : i ∈ I) :
    Forge.Fence L (b/3) (capacity D) (Gate.start P i)
      (Kiln.wall L r (origins I P) (Gate.start P i)) ∧
    Forge.Fence L (b/3) (capacity D) (stop π P (k+1) i)
      (Kiln.wall L r (terminals k I π P) (stop π P (k+1) i)) := by
  have hr' : 0 < r := lt_of_lt_of_le F.guard.radius F.reach
  constructor
  · refine fence hr' hr hd (crowd hg) (fun i hi w hw he =>
      (hg _ hi).light.2.1 _ (hg.sub hw) he) ?_ hi
    intro w hw
    have he := (hg _ hw).near
    rw [← Cabin.total ha] at he
    exact he.trans F.ratio
  refine fence hr' hr hd (crowd hg) (fun i hi w hw he =>
    (hg _ hi).light.2.2.1 _ (hg.sub hw) he) ?_ hi
  intro w hw
  have hh := Choice.torusNorm_le L 0 0
  rw [period_zero,add_zero,norm_zero] at hh
  rw [sub_self]
  exact hh.trans hr'.le

end Bulk.Hearth
