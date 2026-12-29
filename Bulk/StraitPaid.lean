module

public import Bulk.StraitTail

/-! # The matched open weight and the residual two-hit integral -/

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
open BoseGas2D.Gas.Tag (mapped card_block)
variable {A : ℕ} {D : Paths (i+1) j} {X₀ : Paths k j}

def paid (G : Model (Leg j)) (q k : ℕ) (X : Paths k j) (_ : Space) :=
  fac (-pairSum G.E X - fee G q (field G X))

lemma paid_meas (G : Model (Leg j)) (q k : ℕ) :
    Measurable (Function.uncurry (paid G q k)) := by
  have hm : Measurable (pairSum (ι:=Fin k) G.E) := BoseGas2D.Gas.measurable_pairSum G.pair
  exact (fac_meas.comp (hm.neg.sub (fee_meas G q _))).comp measurable_fst

lemma paid_le (G : Model (Leg j)) (q k : ℕ) (X : Paths k j) (y : Space) :
    paid G q k X y ≤ 1 := by
  rw [paid,← fac_zero,fac_le]
  exact sub_nonpos.mpr ((neg_nonpos.mpr (pairSum_nonneg G.pos X)).trans ENNReal.toReal_nonneg)

lemma per_right (G : Model (Leg j)) (q k : ℕ) (H : ℝ) (π : Perm (Fin n)) (i : Fin n)
    (Y : Paths n j) :
    right G q k H _ π i Y ≤ ENNReal.ofReal H * (∑ a : Fin k,
      Breakers.count G q (path π i a.val) Y) +
       2*fac 1*Fairway.lift G (paid G q k) π i Y := by
  by_cases h : k < (orbit π i).card
  · simp only [right,Fairway.lift,paid,h,↓reduceIte]
    refine add_le_add (mul_le_mul_right ?_ _) (le_of_eq ?_)
    · rw [← labels h (fun i => Breakers.count G q i Y)]
      refine Breakers.dominate G q (ids k π i) Y _ _ ?_ ?_
      · intro P;rw [labels h];exact le_rfl
      intro w hw P
      rw [external G h]
      refine sum_le_sum_of_subset_of_nonneg (fun z hz => mem_erase.mpr ⟨?_,mem_univ z⟩)
        fun _ _ _ => G.pos ..
      intro e
      exact (mem_sdiff.mp hz).2 (e.symm ▸ hw)
    rw [fac_mul,Fairway.due,debt_eq G h]
    rw [show pairSum G.E (take k π i Y) + others G k π i Y +
      (-pairSum G.E (take k π i Y) - fee G q (field G (take k π i Y))) =
      others G k π i Y - fee G q (field G (take k π i Y)) by ring]
  rw [right,ite_eq_right h]
  exact bot_le

lemma part_right (G : Model (Leg j)) (q k n : ℕ) (H : ℝ) :
    part G n (charge (right G q k H) _) ≤
      (ENNReal.ofReal H * k)*part G n (fun _ => Breakers.total G q) +
       2*fac 1*part G n (Fairway.charge G (paid G q k)) := by
  have hm : Measurable (Breakers.total G q (n:=n)) :=
    measurable_fun_sum _ fun _ _ => Breakers.count_meas ..
  rw [part_mul _ _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)),
    part_mul _ _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (fac_fin _)),
    ← part_add G n (fun _ X => ENNReal.ofReal H * k * Breakers.total G q X) _
      (fun _ => measurable_const.mul hm)]
  refine part_mono G fun π Y => (sum_le_sum fun i _ => per_right G q k H π i Y).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,counting π k (fun i => Breakers.count G q i Y),← mul_sum,
    mul_assoc (ENNReal.ofReal H)];rfl

end Bulk.Strait
