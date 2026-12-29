module

public import Bulk.SurfsideExposure

/-! # Cutting a pinned bridge at the middle mesh point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surfside
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)

def splitTail (ha : a+1 = 2*(j+1)) : Fin j ⊕ Fin (j+1) ≃ Fin a :=
  finSumFinEquiv.trans (finCongr (by omega))

lemma halves (ha : a+1 = 2*(j+1)) (x : Space) (P : Fin j → Space) (Q : Leg j) :
    let A : Leg a := Fin.cons x (Sum.elim P Q ∘ (splitTail ha).symm)
    blocks ha A 0 = Fin.cons x P ∧ blocks ha A 1 = Q := by
  intro A
  constructor
  · funext i
    cases i using Fin.cases
    · rw [Canal.first (k:=1),Fin.cons_zero]
      rfl
    · rename_i i
      have h : Fin.cast ha.symm (finProdFinEquiv ((0:Fin 2),i.succ)) =
          (splitTail ha (.inl i)).succ := by
        ext;simp [finProdFinEquiv_apply_val,splitTail]
      simp only [blocks,h,A,Fin.cons_succ,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
  funext i
  have h : Fin.cast ha.symm (finProdFinEquiv ((1:Fin 2),i)) =
      (splitTail ha (.inr i)).succ := by
    ext;simp [finProdFinEquiv_apply_val,splitTail];omega
  simp only [blocks,h,A,Fin.cons_succ,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]

lemma divide (ha : a+1 = 2*(j+1)) (L : ℝ) (x : Space)
    {f : Leg j → Leg j → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (∫⁻ P : Leg a, f (blocks ha P 0) (blocks ha P 1) ∂pinned x L a) =
      ∫⁻ z, ∫⁻ Q, ∫⁻ P, f P Q ∂pinned x L j ∂pinned z L j ∂box L := by
  have hm : Measurable (fun P : Leg a => f (blocks ha P 0) (blocks ha P 1)) :=
    Anchor.apply₂ hf ((measurable_pi_apply _).comp (Canal.blocks_meas (k:=1) ha))
      ((measurable_pi_apply _).comp (Canal.blocks_meas (k:=1) ha))
  have hq : Measurable fun Q : Leg j => ∫⁻ P, f P Q ∂pinned x L j :=
    hf.lintegral_prod_left'
  have hq' : (∫⁻ Q, ∫⁻ P, f P Q ∂pinned x L j ∂cellLegs L j) =
      ∫⁻ z, ∫⁻ Q, ∫⁻ P, f P Q ∂pinned x L j ∂pinned z L j ∂box L := by
    erw [Unfold.lintegral_pi_cons (fun _ => box L) hq]
    exact lintegral_congr fun z => (Canal.start z L hq).symm
  rw [Canal.start _ _ hm,← lintegral_comp_relabel (splitTail ha).symm,← hq']
  have hc : Measurable (fun V : Fin j ⊕ Fin (j+1) → Space =>
      f (blocks ha (Fin.cons x (V ∘ (splitTail ha).symm)) 0)
        (blocks ha (Fin.cons x (V ∘ (splitTail ha).symm)) 1)) :=
    hm.comp (f:=fun V : Fin j ⊕ Fin (j+1) → Space => (Fin.cons x (V ∘ (splitTail ha).symm) : Leg a)) (by
      refine Measurable.of_eval fun i => ?_
      cases i using Fin.cases <;>simp only [Fin.cons_zero,Fin.cons_succ,Function.comp_apply] <;>fun_prop)
  rw [lintegral_sum_type hc]
  refine lintegral_congr fun Q => ?_
  rw [Canal.start _ _ (show Measurable fun P => f P Q from hf.comp measurable_prodMk_right)]
  exact lintegral_congr fun P => congrArg₂ f (halves ha x P Q).1 (halves ha x P Q).2

lemma two (ha : a+1 = 2*(j+1)) (L h : ℝ) (y : Space) (P : Leg a) :
    LoopBounds.arc L h h y P =
      LoopBounds.arc L h h (blocks ha P 1 0) (blocks ha P 0) *
      LoopBounds.arc L h h y (blocks ha P 1) := by
  rw [← Canal.arc_blocks (k:=1) ha]
  change (∏ i : Fin 2, blockKernel (hop L h) (blocks ha P i)
    (blockNext (blocks ha P) (fun _ _ => y) i)) = _
  rw [Fin.prod_univ_two,blockKernel_eq_arc,blockKernel_eq_arc]
  rfl

end Bulk.Surfside
