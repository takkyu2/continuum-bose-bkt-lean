module

public import Bulk.KilnLaw
public import Bulk.LaneGraph

/-! # Sets of test points near each end -/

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


structure Ends (L r b D : ℝ) (U : Finset Space) (X : ι → Space) : Prop where
  inj : Function.Injective X
  mem : ∀ i, X i ∈ U
  fence : ∀ i, Forge.Fence L b D (X i) (wall L r U (X i))

lemma Ends.neighbors {U : Finset Space} (e : Ends L r b D U X) (i : ι) (S : Finset ι)
    (h : ∀ w ∈ S, i ≠ w ∧ torusNorm L (X w-X i) ≤ 7*r) :
    Forge.Includes (wall L r U (X i)) S X := by
  refine ⟨e.inj.injOn,fun w hw => mem_filter.mpr ⟨e.mem _,?_,(h w hw).2⟩⟩
  exact fun he => (h w hw).1 (e.inj he).symm

structure Rows (L h r s H b D : ℝ) (n : ℕ) (E : Paths m j)
    (U₁ U₂ : Finset Space) (X Y : ι → Space) : Prop where
  start : Ends L r b D U₁ X
  stop : Ends L r b D U₂ Y
  link : ∀ i, Link L h r s H n E (X i) (Y i)

lemma Rows.pair (e : Rows L h r s H b D n E U₁ U₂ X Y) (i : ι) :
    Pair L h r s H b D n E U₁ U₂ (X i) (Y i) :=
  ⟨e.link i,e.start.fence i,e.stop.fence i⟩

end Bulk.Kiln
