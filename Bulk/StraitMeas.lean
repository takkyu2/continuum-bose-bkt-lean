module

public import Bulk.StraitRoots

/-! # Measurable charge and two-hit error for a moving marked path -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Strait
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
    {v : Space → ℝ≥0∞} {L T β t s h d b x R H c δ θ C ε α η K I B M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

open Fairway (take ids others due)
open BoseGas2D.Gas.Tag (mapped card_block relabel)
variable {A : ℕ} {D : Paths (i+1) j} {X₀ : Paths k j}

lemma amt_pair_meas (G : Model (Leg j)) (ι κ : Type) [Fintype ι] [Fintype κ] :
    Measurable fun z : (ι → Leg j) × (κ → Leg j) => amt (field G z.1) z.2 :=
  measurable_fun_sum _ fun _ _ => measurable_fun_sum _ fun _ _ =>
    Anchor.apply₂ G.pair ((measurable_pi_apply _).comp measurable_snd)
      ((measurable_pi_apply _).comp measurable_fst)

lemma fee_meas (G : Model (Leg j)) (q : ℕ) (ι : Type) [Fintype ι] :
    Measurable fun X : ι → Leg j => fee G q (field G X) := by
  refine Measurable.ennreal_toReal (measurable_fun_sum _ fun i _ => ?_)
  have hh := amt_pair_meas G ι (Fin (i+1))
  have hm : Measurable fun Y : Paths (i+1) j => fac (-amt (0:Leg j → ℝ) Y) :=
    fac_meas.comp (amt_meas (g:=0) measurable_const _).neg
  exact (((loop_meas G _).comp measurable_snd).mul
    (measurable_const.sub hh.neg.exp).ennreal_ofReal |>.mul
    (hm.comp measurable_snd)).lintegral_prod_right'

lemma hit_both (G : Model (Leg j)) (q : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] :
    Measurable fun t : (ι → Leg j) × (κ → Leg j) =>
      disturbance G q (field G t.1) (field G t.2 - field G t.1) := by
  refine measurable_fun_sum _ fun i _ => ?_
  let Ω := ((ι → Leg j) × (κ → Leg j)) × Paths (i+1) j
  have he : Measurable fun p : Ω => amt (field G p.1.1) p.2 :=
    (amt_pair_meas G ι _).comp (f:=fun p : Ω => (p.1.1,p.2)) (by unfold Ω;fun_prop)
  have hh : Measurable fun p : Ω => amt (field G p.1.2 - field G p.1.1) p.2 := by
    simp only [amt,Pi.sub_apply,sum_sub_distrib]
    exact ((amt_pair_meas G κ _).comp (f:=fun p : Ω => (p.1.2,p.2))
      (by unfold Ω;fun_prop)).sub he
  exact (((loop_meas G _).comp measurable_snd).mul
    (measurable_const.sub he.neg.exp).ennreal_ofReal |>.mul
      (measurable_const.sub hh.neg.exp).ennreal_ofReal).lintegral_prod_right'

lemma lawful_right (G : Model (Leg j)) (q k : ℕ) (H : ℝ) : Lawful (right G q k H) where
  meas := by
    intro ι _ _ π i
    change Measurable fun X => right G q k H _ π i X
    unfold right
    split
    · exact (measurable_const.mul ((hit_both G q (Fin k) ι).comp
        (f:=fun X => (take k π i X,X)) ((Fairway.take_meas k π i).prodMk measurable_id))).add
          (measurable_const.mul (fac_meas.comp ((debt_meas G k π i).sub
            ((fee_meas G q (Fin k)).comp (Fairway.take_meas _ _ _)))))
    exact measurable_const
  symm := by
    intro ι κ _ _ _ _ e π i Y
    rw [right,right,BoseGas2D.Gas.Tag.relabel,card_map,take_relabel,debt_map G e _ Y,field_map G e Y]

end Bulk.Strait
