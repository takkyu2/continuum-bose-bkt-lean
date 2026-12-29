module

public import Bulk.AnchorGrid

/-! # Bounded endpoint factors in the exterior integral -/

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

lemma cost_meas (L t R D : ℝ) (O : Fin m → Space) :
    Measurable (Function.uncurry (Canal.cost L t R D O)) :=
  measurable_const.mul ((Mast.far_meas L R 0 O).test_meas.mul
    (measurable_hop _ _ measurable_fst measurable_snd))

lemma apply₂ {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] {f : A → B} {g : A → C} {F : B → C → D}
    (hF : Measurable (Function.uncurry F)) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => F (f a) (g a)) := hF.comp (hf.prodMk hg)

lemma charge_meas (L t R D : ℝ) (O : Fin m → Space) :
    Measurable (Function.uncurry (Harbor.charge (r:=r) (p:=p) L t R D O)) := by
  unfold Function.uncurry Harbor.charge
  refine Finset.measurable_prod _ fun i _ => ?_
  exact apply₂ (cost_meas L t R D O) ((measurable_pi_apply i).comp measurable_fst)
    ((measurable_pi_apply _).comp measurable_snd)

lemma charge_bound (hL : 0 < L) (ht : 0 < t) (R D : ℝ) (O : Fin m → Space)
    (P : Vec Space r) (Q : Vec Space (r+p)) :
    Harbor.charge L t R D O P Q ≤ (ENNReal.ofReal (Canal.rate D) * pheat L (2*t) 0)^r := by
  refine le_trans (prod_le_prod' (g:=fun _ => ENNReal.ofReal (Canal.rate D) * pheat L (2*t) 0)
    (fun i _ => mul_le_mul_right ?_ _)) ?_
  · exact (mul_le_of_le_one_left' (by unfold Keel.test Deck.flag;split <;>simp)).trans
      (hop_le hL (by positivity) _ _)
  simp

lemma ends_meas :
    Measurable (Function.uncurry (Harbor.ends (r:=r) (p:=p))) := by
  unfold Function.uncurry Harbor.ends
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [Function.comp_apply]
  cases (finSumFinEquiv : Back r p ≃ Fin (r+p)).symm i <;>simp only [Sum.elim_inl,Sum.elim_inr] <;>fun_prop

lemma target_meas (P : Vec Space r) (τ : Perm (Fin (r+p))) :
    Measurable (fun Q => Harbor.ends P Q ∘ τ) := by
  have he : Measurable (Harbor.ends (p:=p) P) := ends_meas.comp measurable_prodMk_left
  exact measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp he

end Bulk.Anchor
