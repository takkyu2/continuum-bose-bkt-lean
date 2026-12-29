module

public import Bulk.HarborView

/-! # Measurability of the separated weights -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Harbor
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

lemma full_meas (hv : Measurable v) (L h : ℝ) (l j : ℕ) (ρ : Perm (Fin n)) :
    Measurable (full (j:=j) v L h l ρ) :=
  Shore.dens_meas (measurable_blockKernel L h) (measurable_legEnergy hv L h l j) ρ

lemma assigned_meas (L R s : ℝ) (O : Fin m → Space) (e : Deck.Map (Fin n) (k+1) r) (j : ℕ) :
    Measurable (assigned (j:=j) L R s O e) := by
  unfold assigned
  refine Finset.measurable_prod _ fun i _ =>
    Measurable.ite (fail_meas ?_ ?_ _ _ _ _) measurable_const measurable_const <;> fun_prop

lemma next_meas {D : Type*} [MeasurableSpace D] {f g : D → Leg j}
    (hf : Measurable f) (hg : Measurable g) (u : Fin (j+1)) :
    Measurable (fun d => blockNext (f d) (g d) u) := by
  unfold blockNext
  split <;> fun_prop

lemma weight_meas (L h R s : ℝ) (O : Fin m → Space) (z : Space) :
    Measurable (Canal.weight (j:=j) (k:=k) L h R s O z) := by
  unfold Canal.weight
  refine Measurable.mul ?_ (Measurable.ite (fail_meas measurable_id measurable_const _ _ _ _)
    measurable_const measurable_const)
  unfold chain
  simp only [blockKernel]
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun u _ =>
    measurable_hop _ _ (by fun_prop) (next_meas (measurable_pi_apply i) ?_ u)
  unfold blockNext
  split <;> fun_prop

lemma gas_meas (L h : ℝ) (l : ℕ) (v : Space → ℝ≥0∞) (W : Paths (r+p) j)
    (τ : Perm (Fin (r+p))) : Measurable (fun P : Vec Space r => gas v L h l W (target P W τ)) := by
  unfold gas product target ends
  refine Measurable.mul (Finset.measurable_prod _ (fun i _ =>
    measurable_arc _ _ _ ?_ measurable_const)) measurable_const
  simp only [Function.comp_apply]
  cases finSumFinEquiv.symm (τ i) <;>simp only [Sum.elim_inl,Sum.elim_inr] <;>fun_prop

end Bulk.Harbor
