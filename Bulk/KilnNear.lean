module

public import Bulk.KilnSite

/-! # All interacting neighbours are charged to both ends -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Kiln
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Cabin
variable {q M ξ : ℝ} {U₁ U₂ : Finset Space}
variable {F : Plan ha v C R L h r s A H b M D ε ξ q}
variable {X Y : ι → Space}
variable [Fintype ι]


lemma Rows.near (F : Fit ha v C R L h r s A H)
    (e : Rows L h r s H b D (k+1) E U₁ U₂ X Y) (i : ι) :
    Forge.Includes (wall L r U₁ (X i)) ((Lane.graph L r Y).neighborFinset i) X ∧
    Forge.Includes (wall L r U₂ (Y i)) ((Lane.graph L r Y).neighborFinset i) Y := by
  have he (w) (hw : w ∈ (Lane.graph L r Y).neighborFinset i) :
      i ≠ w ∧ torusNorm L (Y w-Y i) ≤ 5*r := by
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact hw
  constructor
  · apply e.start.neighbors
    intro w hw
    refine ⟨(he w hw).1,?_⟩
    have ht := triangle L (X w) (Y w) (X i)
    rw [Choice.torusNorm_sub_comm L (X w) (Y w)] at ht
    linarith only [ht,triangle L (Y w) (Y i) (X i),F.close (e.link w),F.close (e.link i),(he w hw).2]
  apply e.stop.neighbors
  exact fun w hw => ⟨(he w hw).1,by linarith [(he w hw).2,torusNorm_nonneg L (Y w-Y i)]⟩

def laws (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r ε : ℝ) (l : ℕ)
    (E : Paths m j) (U₁ U₂ : Finset Space) (X Y : ι → Space) :=
  fun i => law ha v L h r ε l E U₁ U₂ (X i) (Y i)

lemma apart (F : Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Rows L h r s H b D (k+1) E U₁ U₂ X Y) (l : ℕ) :
    (system F.meas L F.step l (k+1) j).Apart
      (laws ha v L h r ε l E U₁ U₂ X Y) (Lane.graph L r Y) := by
  let μ := laws ha v L h r ε l E U₁ U₂ X Y
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => prob F (e.pair i) l
  have hp : ∀ᵐ P ∂Measure.pi μ, ∀ i, Inside L r (X i) (P i) := by
    refine ae_all_iff.2 fun i => ?_
    refine (Measure.tendsto_eval_ae_ae (μ:=μ) (i:=i)).eventually ?_
    filter_upwards [supported ha F.meas L h r ε l E U₁ U₂ (X i) (Y i)] with P hP
    exact hP.1
  filter_upwards [hp] with P hP
  intro i w hi hw
  have he : 5*r < torusNorm L (Y w-Y i) := lt_of_not_ge (fun h => hw ⟨hi,h⟩)
  exact clear F.guard F.reach (hP i) (hP w) (F.close (e.link i)) (F.close (e.link w)) he l h

end Bulk.Kiln
