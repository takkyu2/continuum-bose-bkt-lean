module

public import Bulk.SoundSource

/-! # Free endpoint and uniform one-point marginal -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sound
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


open Unfold
open BoseGas2D.Gas.LoopBounds (blocks blockKernel blockNext)
open Inshore (gas mesh)
open Fairway (kernel width)
open Strait (paid)
open Deck (flag)
open Classical
variable {G : Model (Leg j)} {P Q : Leg j} {X' : ι → Leg j} {Y' : Paths n j}
    {x' y' z' : Space} {f g' : Space → ℝ≥0∞}

open Anchor (apply₂)
open Canal (bridge)
variable {W W' : Paths (k+1) j → Space → ℝ≥0∞} {K₀ : Space → Space → ℝ≥0∞}

open Shoal (Inside)
open Lagoon (disk)
open Inward (duration)
open Metric (ball)
variable {ρ B₀ : ℝ}

open ChannelLoop (Source)
open Fjord (door gate size)
open Inward (duration_pos Guard potential potential_meas phase)
open Canal (chain)
open BoseGas2D.Gas.LoopBounds (lintegral_blocks lintegral_pi_succ lintegral_pi_zero)
variable {hm : Measurable (Function.uncurry W)} {F : Leg a → ℝ≥0∞}

lemma integrate_arc (L h : ℝ) (hf : Measurable F) (hg : Measurable g') :
    (∫⁻ w, (∫⁻ z, LoopBounds.arc L h h z w * F w ∂box L) * g' (w 0) ∂cellLegs L a) =
      ∫⁻ y, (∫⁻ z, bridge L h y z F ∂box L) * g' y ∂box L := by
  have he : Measurable fun p : Leg a × Space => LoopBounds.arc L h h p.2 p.1 * F p.1 :=
    (measurable_arc _ _ _ measurable_snd measurable_fst).mul (hf.comp measurable_fst)
  erw [pin L he.lintegral_prod_right' hg]
  exact lintegral_congr fun y => congrArg (· * g' y) (lintegral_lintegral_swap he.aemeasurable)

lemma arc_total (hL : 0 < L) (hh : 0 < h) (y : Space) (a : ℕ) :
    (∫⁻ z, bridge L h y z (fun _ : Leg a => 1) ∂box L) = 1 := by
  simp_rw [Canal.mass hL hh]
  exact lintegral_hop hL (duration_pos hh a) y

lemma arc_one (hL : 0 < L) (hh : 0 < h) (i : Fin (a+1)) (hf : Measurable f) :
    (∫⁻ y, ∫⁻ z, bridge L h y z (fun w => f (w i)) ∂box L ∂box L) =
      ∫⁻ w, f w ∂box L := by
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    subst i
    simp_rw [Cabin.zero hL hh _ _ _ hf]
    refine lintegral_congr fun y => ?_
    rw [lintegral_mul_const _ (by fun_prop)]
    exact congrArg (· * f y) (lintegral_hop hL (duration_pos hh a) y) |>.trans (one_mul _)
  have ht : 0 < phase h i := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) hh
  have hu := sub_pos.mpr (Cabin.short_phase hh i)
  simp_rw [Cabin.at_time hL hh _ _ _ (Nat.pos_of_ne_zero hi) hf]
  have he (y : Space) :
      (∫⁻ z, ∫⁻ w, hop L (phase h i) y w *
        (hop L (duration h a - phase h i) w z * f w) ∂box L ∂box L) =
        ∫⁻ w, hop L (phase h i) y w * f w ∂box L := by
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun w => ?_
    rw [lintegral_const_mul _ (by fun_prop),lintegral_mul_const _ (by fun_prop)]
    have he : (∫⁻ z, hop L (duration h a - phase h i) w z ∂box L) = 1 :=
      lintegral_hop hL hu _
    rw [he,one_mul]
  erw [lintegral_congr (μ:=box L) he,lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun w => ?_
  rw [lintegral_mul_const _ (by fun_prop)]
  simp_rw [hop,pheat_sub_comm _ _ w]
  exact (congrArg (· * f w) (lintegral_hop hL ht w)).trans (one_mul _)

lemma strip_mass (hL : 0 < L) (hh : 0 < h) (hR : 0 < R) (hw : ∀ X y, W X y ≤ 1) :
    ∫⁻ X, (localSource L h R s o W hm).weightSum X ∂base L (k+1) j ≤ size R := by
  rw [flatten (width k j)]
  have he := integrate_arc (a:=Fairway.span k j) L h (F:=fun _ => 1) measurable_const
    (Fjord.door_meas L R o)
  simp only [arc_total hL hh,one_mul,mul_one] at he
  refine le_trans ?_ (he.le.trans (Fjord.door_size hL hR o))
  refine lintegral_mono fun w => ?_
  rw [← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_mono fun z => (first_bound hw _ _).trans_eq ?_
  rw [Canal.first,Canal.arc_blocks]

end Bulk.Sound
