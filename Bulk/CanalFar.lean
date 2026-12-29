module

public import Bulk.CanalTail
public import Bulk.CanalBlocks

/-! # A test for long segments of the grid rooted in specified balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Canal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

def Escapes (L s : ℝ) (X : Strip (k+1) j) (z : Space) :=
  (∃ i u, s < torusNorm L (X i u-X 0 0)) ∨ s < torusNorm L (z-X 0 0)

def Fail (L R s : ℝ) (O : Fin m → Space) (X : Strip (k+1) j) (z : Space) :=
  Mast.At L R O (X 0 0) ∧ Escapes L s X z

lemma fail_meas {D : Type*} [MeasurableSpace D] {f : D → Strip (k+1) j} {g : D → Space}
    (hf : Measurable f) (hg : Measurable g) (L R s : ℝ) (O : Fin m → Space) :
    MeasurableSet {d | Fail L R s O (f d) (g d)} := by
  have hm (i : Fin (k+1)) (u : Fin (j+1)) : Measurable (fun d => f d i u) := by fun_prop
  unfold Fail Mast.At Escapes
  rw [Set.setOf_and,Set.setOf_or,Set.ofPred_exists,Set.ofPred_exists]
  refine (MeasurableSet.iUnion fun i => ?_).inter
    ((MeasurableSet.iUnion fun i => ?_).union ?_)
  · exact measurableSet_lt ((Choice.measurable_torusNorm L).comp
      ((hm 0 0).sub measurable_const)) measurable_const
  · rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun u => measurableSet_lt measurable_const
      ((Choice.measurable_torusNorm L).comp ((hm i u).sub (hm 0 0)))
  exact measurableSet_lt measurable_const ((Choice.measurable_torusNorm L).comp (hg.sub (hm 0 0)))

lemma escapes_wide (ha : a+1 = (k+1)*(j+1)) {w : Leg a}
    (he : Escapes L s (blocks ha w) z) : Wide L s z w := by
  have h₀ : withEnd w z (0 : Fin (a+1)).castSucc = w 0 := Fin.snoc_castSucc _ _ _
  rcases he with ⟨i,u,h⟩|h
  · let b := Fin.cast ha.symm (finProdFinEquiv (i,u))
    refine ⟨b.castSucc,(0 : Fin (a+1)).castSucc,?_⟩
    rw [h₀,withEnd,Fin.snoc_castSucc]
    rw [first ha] at h
    exact h
  refine ⟨Fin.last _,(0 : Fin (a+1)).castSucc,?_⟩
  rw [h₀,FreePaths.withEnd_last]
  rw [first ha] at h
  exact h

end Bulk.Canal
