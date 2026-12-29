module

public import Bulk.StraitRestore
public import Bulk.ChannelPositive

/-! # The field of the marked segment and that of its complement -/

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

def debt (G : Model (Leg j)) (P : Paths k j) (X : ι → Leg j) :=
  amt (field G P) X - amt (field G P) P

def left (G : Model (Leg j)) (q k : ℕ) (H : ℝ) : Root (Leg j) :=
  fun _ _ _ π i X => if k < (orbit π i).card then
    clip H (debt G (take k π i X) X - Shore.total q (field G (take k π i X)) π X)
    else 0

def right (G : Model (Leg j)) (q k : ℕ) (H : ℝ) : Root (Leg j) :=
  fun _ _ _ π i X => if k < (orbit π i).card then
    ENNReal.ofReal H * disturbance G q (field G (take k π i X)) (field G X-field G (take k π i X)) +
      2*fac 1*fac (debt G (take k π i X) X-fee G q (field G (take k π i X)))
    else 0

lemma take_map (k : ℕ) (e : ι ↪ κ) (π : Perm ι) (σ : Perm κ)
    (h : ∀ x, σ (e x) = e (π x)) (i : ι) (Y : κ → Leg j) :
    take k σ (e i) Y = take k π i (Y ∘ e) := by
  have he (l : ℕ) : path σ (e i) l = e (path π i l) := by
    induction l with
    | zero => simp
    | succ l ih => rw [Sail.step,Sail.step,ih,h]
  exact funext fun a => congrArg Y (he _)

lemma take_relabel (k : ℕ) (e : ι ≃ κ) (π : Perm ι) (i : ι) (Y : κ → Leg j) :
    take k (e.permCongr π) (e i) Y = take k π i (Y ∘ e) :=
  take_map k e.toEmbedding π _ (by intro x;simp) i Y

omit [DecidableEq ι] [DecidableEq κ] in
lemma debt_map (G : Model (Leg j)) (e : ι ≃ κ) (P : Paths k j) (Y : κ → Leg j) :
    debt G P Y = debt G P (Y ∘ e) := by
  unfold debt
  rw [across G P Y,field_map G e Y,← across]

omit [DecidableEq ι] in
lemma debt_meas (G : Model (Leg j)) (k : ℕ) (π : Perm ι) (i : ι) :
    Measurable fun X => debt G (take k π i X) X := by
  unfold debt amt field take
  refine Measurable.sub ?_ ?_ <;>
    exact measurable_fun_sum _ fun _ _ => measurable_fun_sum _ fun _ _ =>
      Anchor.apply₂ G.pair (measurable_pi_apply _) (measurable_pi_apply _)

lemma lawful_left (G : Model (Leg j)) (q k : ℕ) (H : ℝ) : Lawful (left G q k H) where
  meas := by
    intro ι _ _ π i
    change Measurable fun X => left G q k H _ π i X
    unfold left
    split
    · refine measurable_const.min (((debt_meas G k π i).sub
        (measurable_fun_sum _ fun w _ => ?_)).ennreal_ofReal)
      unfold Shore.score
      split
      · exact measurable_fun_sum _ fun _ _ =>
          Anchor.apply₂ G.pair (measurable_pi_apply _) (measurable_pi_apply _)
      exact measurable_const
    exact measurable_const
  symm := by
    intro ι κ _ _ _ _ e π i Y
    rw [left,left,BoseGas2D.Gas.Tag.relabel,card_map,take_relabel,debt_map G e _ Y,Shore.total_map]

end Bulk.Strait
