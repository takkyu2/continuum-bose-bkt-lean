module

public import Bulk.SideSplit

/-! # Summing once over classes of permutations that agree off the chosen rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Side
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}


def key (G : Finset (Fin n)) (σ : Perm (Fin n)) (i : Fin n) :=
  if i ∈ G then i else σ i

lemma same : key G π = key G σ ↔ Agree G σ π := by
  constructor
  · intro he i hi
    simpa [key,hi] using congrFun he.symm i
  intro he
  funext i
  by_cases hi : i ∈ G
  · simp [key,hi]
  simp [key,hi,he _ hi]

lemma class_sum (F : Perm (Fin n) → ℝ≥0∞) (σ : Perm (Fin n))
    (hf : ∀ π, ¬ G ⊆ starts π (k+1) W → F π = 0) :
    (∑ π with key G π = key G σ, F π) =
      ∑ π, if Aligned k W G σ π then F π else 0 := by
  rw [sum_filter]
  refine sum_congr rfl fun π _ => ?_
  by_cases hh : G ⊆ starts π (k+1) W
  · have he : key G π = key G σ ↔ Aligned k W G σ π := by
      rw [same]
      refine ⟨fun h => ?_,fun h => h.agree⟩
      exact (show Aligned k W G π σ from ⟨hh,fun i hi => (h i hi).symm⟩).symm
    simp only [he]
  simp [hf π hh]

lemma classes (F R : Perm (Fin n) → ℝ≥0∞)
    (hf : ∀ π, ¬ G ⊆ starts π (k+1) W → F π = 0)
    (hr : ∀ π, ¬ G ⊆ starts π (k+1) W → R π = 0)
    (h : ∀ σ, (∑ π, if Aligned k W G σ π then F π else 0) * K ≤
      ∑ π, if Aligned k W G σ π then R π else 0) :
    (∑ π, F π) * K ≤ ∑ π, R π := by
  have hu (π : Perm (Fin n)) (_ : π ∈ univ) : key G π ∈ univ.image (key G) :=
    mem_image_of_mem _ (mem_univ _)
  rw [← sum_fiberwise_of_maps_to hu F,← sum_fiberwise_of_maps_to hu R,sum_mul]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hy
  rw [class_sum F σ hf,class_sum R σ hr]
  exact h σ

end Bulk.Side
