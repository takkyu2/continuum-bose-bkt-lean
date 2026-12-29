module

public import Bulk.AnchorCost

/-! # Two diagonal heat kernels on one-step strings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Anchor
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

def orient (r p : ℕ) : Fin (r+p) ⊕ Fin r ≃ Frame 1 r p :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr
    (⟨fun i => (i,0),Prod.fst,fun _ => rfl,fun u => Prod.ext rfl (Subsingleton.elim _ _)⟩ :
      Fin r ≃ Fin r × Fin 1) finSumFinEquiv.symm).trans (fromZero 1))

def stow (P : Vec Space r) (Q : Vec Space (r+p)) : Keel.Layout 1 r p :=
  Sum.elim Q P ∘ (orient r p).symm

lemma stow_first (P : Vec Space r) (Q : Vec Space (r+p)) (i : Fin r) :
    stow P Q (.inl (i,0)) = P i := by
  change Sum.elim Q P ((orient r p).symm (orient r p (.inr i))) = _
  rw [Equiv.symm_apply_apply];rfl

lemma stow_Q (P : Vec Space r) (Q : Vec Space (r+p)) :
    Keel.ends (fromZero _) (stow P Q) = Q := by
  funext i
  change Sum.elim Q P ((orient r p).symm (orient r p (.inl i))) = _
  rw [Equiv.symm_apply_apply];rfl

lemma stow_last (P : Vec Space r) (Q : Vec Space (r+p)) (i : Fin r) :
    stow P Q (.inl (i,Fin.last 1)) = Q (Keel.left r p i) := by
  have he := congrFun (stow_Q P Q) (Keel.left r p i)
  simpa [Keel.ends,Keel.left] using he

lemma stow_P (P : Vec Space r) (Q : Vec Space (r+p)) :
    Keel.ends (toLast _) (stow P Q) = Harbor.ends P Q := by
  funext i
  simp only [Keel.ends,Harbor.ends,Function.comp_apply]
  cases finSumFinEquiv.symm i with
  | inl u => exact stow_first P Q u
  | inr u =>
    have he := congrFun (stow_Q P Q) (finSumFinEquiv (.inr u))
    simpa [Keel.ends] using he

lemma stow_cost (L t R D : ℝ) (O : Fin m → Space) (P : Vec Space r) (Q : Vec Space (r+p)) :
    Harbor.charge L t R D O P Q = ENNReal.ofReal (Canal.rate D)^r *
      Keel.bundle L (2*t) (Keel.test (Mast.Far L R 0 O)) (stow P Q) := by
  unfold Harbor.charge Canal.cost
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  refine congrArg (_ * ·) (prod_congr rfl (fun i _ => ?_))
  simp only [LoopBounds.inner,Fin.prod_univ_one,Fin.castSucc_zero,stow_first]
  rw [stow_last]
  exact congrArg (_ * ·) (congrArg (hop L (2*t) (P i)) (stow_last P Q i).symm)

end Bulk.Anchor
