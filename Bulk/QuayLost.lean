module

public import Bulk.QuayControl

/-! # Passing selection of separated endpoints to every sufficiently fine grid -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quay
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

lemma constant {D : Type*} [MeasurableSpace D] (P : Prop) : MeasurableSet { _w : D | P } := by
  by_cases h : P <;> simp [h]

lemma distance {D : Type*} [MeasurableSpace D] {f g : D → Space} (hf : Measurable f)
    (hg : Measurable g) (L : ℝ) : Measurable (fun d => torusNorm L (f d-g d)) :=
  (Choice.measurable_torusNorm L).comp (hf.sub hg)

lemma lost_meas (L R b s x : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n)) :
    Measurable (Dock.lost L R b s x O k π) := by
  refine Measurable.ite (show MeasurableSet { P | Dock.Suitable L R b s x O k π P } from ?_)
    measurable_const measurable_const
  unfold Dock.Suitable
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun S => ?_
  rw [Set.setOf_and,Set.setOf_and]
  refine (constant (D:=Vec Space n) _).inter (MeasurableSet.inter ?_ (constant (D:=Vec Space n) _))
  refine Survive.measurableSet_forall_mem S fun i => ?_
  simp only [Set.setOf_and]
  refine (constant (D:=Vec Space n) _).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun _ => measurableSet_lt
      (distance (D:=Vec Space n) (measurable_pi_apply _) measurable_const L) measurable_const
  · exact measurableSet_lt (distance (D:=Vec Space n) (measurable_pi_apply _) (measurable_pi_apply _) L)
      measurable_const
  refine Survive.measurableSet_forall_mem S fun l => ?_
  by_cases h : i = l
  · simp [h]
  simp only [h,true_implies,ne_eq,not_false_eq_true,Set.setOf_and]
  exact (measurableSet_le measurable_const (distance (D:=Vec Space n) (measurable_pi_apply _)
    (measurable_pi_apply _) L)).inter
    (measurableSet_le measurable_const (distance (D:=Vec Space n) (measurable_pi_apply _) (measurable_pi_apply _) L))

lemma lift_cap (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F : Perm (Fin n) → Vec Space n → ℝ≥0∞} (hf : ∀ ρ, Measurable (F ρ))
    (hu : ∀ ρ P, F ρ P ≤ 1) (hb : Tide.trace hv hL hT F ≤ fac x * Surf.Z v L T n) :
    ∀ᶠ j in atTop, sample hv hL T n j (lift F) ≤ 2*(fac x * Surf.Z v L T n) := by
  have hk : 0 < fac x * Surf.Z v L T n :=
    pos_iff_ne_zero.mpr (mul_ne_zero (fac_pos _).ne' (ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT n)).ne')
  have hk' : fac x * Surf.Z v L T n ≠ ∞ := ENNReal.mul_ne_top (fac_fin _) ENNReal.ofReal_ne_top
  have he : fac x * Surf.Z v L T n < 2*(fac x * Surf.Z v L T n) := by
    conv_lhs => rw [← one_mul (fac x * Surf.Z v L T n)]
    rw [ENNReal.mul_lt_mul_iff_left hk.ne' hk']
    norm_num
  exact ((physical hv hL hT hf hu).eventually (gt_mem_nhds (hb.trans_lt he))).mono
    fun _ h => le_of_lt h

end Bulk.Quay
