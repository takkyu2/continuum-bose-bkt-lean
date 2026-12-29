module

public import Bulk.LockRows
public import Bulk.PortSettle

/-! # Coarser observation maps preserve witnesses for confined strings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lock
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold
open Harbor Filter Topology
open Anchor Mast Cane
open BoseGas2D.Gas (orbit)
variable {u B y D : ℝ}
open Quay
variable {π : Perm (Fin n)} {R₀ : ℝ}
open Port
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi)

lemma inner_meas (L s : ℝ) (π : Perm (Fin n)) (q : ℕ) (i : Fin n) :
    MeasurableSet {Y : Paths n k | ∀ t : Fin (q+1), ∀ u,
       torusNorm L (Y (path π i t.val) u-Y i 0) ≤ s} := by
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (Quay.distance (D:=Paths n k) ?_ ?_ L) measurable_const <;> fun_prop

lemma loss_meas (L R b s x : ℝ) (O : Fin m → Space) (q : ℕ) (π : Perm (Fin n)) :
    Measurable (Port.loss (j:=k) L R b s x O q π) := by
  refine Measurable.ite (show MeasurableSet { Y : Paths n k | Good L R b s x O q π Y }
    from ?_) measurable_const measurable_const
  unfold Good
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun S => ?_
  rw [Set.setOf_and,Set.setOf_and]
  refine (constant (D:=Paths n k) _).inter (MeasurableSet.inter ?_ (constant (D:=Paths n k) _))
  refine Survive.measurableSet_forall_mem S fun i => ?_
  simp only [Set.setOf_and]
  refine (constant (D:=Paths n k) _).inter
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ((inner_meas L s π q i).inter ?_)))
  · unfold At Inside
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun _ => measurableSet_lt
      (Quay.distance (D:=Paths n k) (by fun_prop) measurable_const L) measurable_const
  · exact measurableSet_lt (Quay.distance (D:=Paths n k) (by fun_prop) (by fun_prop) L)
      measurable_const
  refine Survive.measurableSet_forall_mem S fun l => ?_
  by_cases h : i = l
  · simp [h]
  simp only [h,true_implies,ne_eq,not_false_eq_true,Set.setOf_and]
  refine MeasurableSet.inter (measurableSet_le measurable_const
    (Quay.distance (D:=Paths n k) ?_ ?_ L)) (measurableSet_le measurable_const
    (Quay.distance (D:=Paths n k) ?_ ?_ L)) <;> fun_prop

lemma coarse (ha : a+1 = (k+1)*(j+1)) (Y : Paths n a)
    (L R b s x : ℝ) (O : Fin m → Space) (q : ℕ) (π : Perm (Fin n)) :
    Port.loss L R b s x O q π (value (read (divide ha Y))) ≤ Port.loss L R b s x O q π Y := by
  let Z := value (read (divide ha Y))
  have hz (i) : Z i 0 = Y i 0 := Canal.first ha (Y i)
  have hg : Good L R b s x O q π Y → Good L R b s x O q π Z := by
    rintro ⟨S,hS,hp,hu⟩
    refine ⟨S,hS,fun i hi => ?_,hu⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hp i hi
    simp only [hz]
    exact ⟨h₁,h₂,h₃,fun t u => h₄ t (Fin.cast ha.symm (finProdFinEquiv (u,0))),h₅⟩
  unfold Port.loss
  split
  · exact zero_le
  rename_i he
  rw [if_neg (he ∘ hg)]

end Bulk.Lock
