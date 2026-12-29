module

public import Bulk.GulfEnergy

/-! # Subadditivity of the cost of contact with short cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gulf
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds
open Half hiding fraction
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

open Sound (fraction localSource cross base)
open Shore (dens)
open BoseGas2D.Gas (pairSum_comp)
open BoseGas2D.Gas.LoopBounds (links_blocks)
variable {Z : Paths (l+1) j} {Y₀ : Paths p j} {γ e a₀ : ℝ}

lemma price_add (G : Model (Leg j)) (q : ℕ) (hg : ∀ P, 0 ≤ g P)
    (hw : ∀ P, 0 ≤ w P) (hm : Measurable w) :
    price G q (g+w) 0 ≤ price G q g 0 + price G q w 0 := by
  unfold price
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : Measurable fun Z => loop G i Z * hit w Z * fac (-amt 0 Z) :=
    ((loop_meas G i).mul (hit_meas hm _)).mul
      (fac_meas.comp (amt_meas (g:=0) measurable_const _).neg)
  unfold Littoral.cost
  rw [← lintegral_add_right _ he]
  exact lintegral_mono fun Z => (mul_le_mul_left (mul_le_mul_right
    (hit_add hg hw Z) _) _).trans_eq (by rw [mul_add,add_mul])

lemma price_sum (G : Model (Leg j)) (q : ℕ) (f : Fin m → Leg j → ℝ)
    (hf : ∀ i P, 0 ≤ f i P) (hm : ∀ i, Measurable (f i)) (S : Finset (Fin m)) :
    price G q (∑ i ∈ S, f i) 0 ≤ ∑ i ∈ S, price G q (f i) 0 := by
  induction S using Finset.induction_on with
  | empty => simp [price,Littoral.cost,hit,amt]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,add_comm (f i),add_comm (price ..)]
    have ht (P) : 0 ≤ (∑ i ∈ S, f i) P := by
      rw [_root_.Finset.sum_apply];exact sum_nonneg fun i _ => hf i _
    exact (price_add G q ht (hf i) (hm i)).trans (add_le_add ih le_rfl)

lemma price_real (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hd : 0 < d)
    (hc : Lagoon.turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d)) (Z : Paths m j) :
    let G := gas hv hL hh j
    price G q (field G Z) 0 = ENNReal.ofReal (fee G q (field G Z)) :=
  (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (Inshore.cost hv hL hh hd hc Z))).symm

lemma fee_sum (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hd : 0 < d)
    (hc : Lagoon.turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (hl : l = m*k) (Z : Paths l j) :
    let G := gas hv hL hh j
    fee G q (field G Z) ≤ ∑ i, fee G q (field G (blocks hl Z i)) := by
  intro G
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg (fun _ _ => ENNReal.toReal_nonneg) :
    0 ≤ ∑ i, fee G q (field G (blocks hl Z i))),
    ENNReal.ofReal_sum_of_nonneg (f:=fun i => fee G q (field G (blocks hl Z i)))
      (fun _ _ => ENNReal.toReal_nonneg)]
  have he (n : ℕ) (Y : Paths n j) :
      ENNReal.ofReal (fee G q (field G Y)) = price G q (field G Y) 0 :=
    (price_real hv hL hh hd hc Y).symm
  simp_rw [he]
  rw [fields hl]
  exact price_sum G q (fun i => field G (blocks hl Z i)) (fun _ => field_nn _ _)
    (fun _ => field_meas _ _) _

lemma adjusted (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hd : 0 < d)
    (hc : Lagoon.turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (hl : l = m*k) (Z : Paths l j) (hx : 0 ≤ x)
    (he : (Real.exp x-1)*(k*(2*d*(duration h j*strength v))) ≤ 1) :
    let G := gas hv hL hh j
    fee G q (field G Z) * Real.exp x ≤ ∑ i, fee G q (field G (blocks hl Z i)) + m := by
  intro G
  have hh' : (Real.exp x-1) * fee G q (field G Z) ≤ m := by
    refine (mul_le_mul_of_nonneg_left (Inshore.fee_bound hv hL hh hd hc Z)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx))).trans ?_
    rw [Fintype.card_fin,hl,Nat.cast_mul]
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left he
      (Nat.cast_nonneg m)).trans_eq (mul_one _))
  linarith only [hh',show fee G q (field G Z) ≤ ∑ i, fee G q (field G (blocks hl Z i)) from
    fee_sum hv hL hh hd hc hl Z]

end Bulk.Gulf
