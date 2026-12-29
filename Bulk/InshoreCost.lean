module

public import Bulk.InshoreGas
public import Bulk.InwardPhase

/-! # Uniform short-loop costs, with the factor of the cycle length cancelled -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inshore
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


open Inward (duration)
open Lagoon (turns)

omit [DecidableEq ι] in
lemma cost (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hd : 0 < d)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d)) (X : ι → Leg j) :
    let G := gas hv hL hh j
    price G q (field G X) 0 ≤ ENNReal.ofReal (Fintype.card ι * (2*d*(duration h j*strength v))) := by
  intro G
  have ht : 0 < duration h j := by unfold duration;positivity
  have hi := strength_nn v
  have he : j*h+h = duration h j := by unfold duration;push_cast;ring
  have hx (i : ℕ) :
      Littoral.cost G (field G X) 0 i ≤ Fintype.card ι * (hop L ((i+1:ℕ)*duration h j) 0 0 *
        ENNReal.ofReal (duration h j*strength v)) := by
    refine loop_test _ _ _ (fun a P => ?_)
    simpa only [hop,sub_self,he] using payment hv hL hh i a P
  refine (sum_le_sum (fun i (_ : i ∈ range q) => hx i)).trans ?_
  rw [← mul_sum,← sum_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*d)]
  exact mul_le_mul_right (mul_le_mul_left hc _) _

omit [DecidableEq ι] in
lemma control (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hd : 0 < d)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d)) (X : ι → Leg j)
    (hw : Measurable w) (h₀ : ∀ z, 0 ≤ w z) :
    let G := gas hv hL hh j
    Control G q (field G X) w (q*(2*d*(duration h j*strength v))) := by
  intro G
  have ht : 0 < duration h j := by unfold duration;positivity
  have hi := strength_nn v
  refine ⟨field_meas _ _,hw,field_nn _ _,h₀,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cost hv hL hh hd hc X),by positivity,?_⟩
  intro i hi' Z
  refine (cost hv hL hh hd hc Z).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi') (by positivity)

omit [DecidableEq ι] in
lemma fee_bound (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hd : 0 < d)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d)) (X : ι → Leg j) :
    let G := gas hv hL hh j
    fee G q (field G X) ≤ Fintype.card ι * (2*d*(duration h j*strength v)) := by
  have ht : 0 < duration h j := by unfold duration;positivity
  have hi := strength_nn v
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (cost hv hL hh hd hc X)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

lemma mesh_time (hT : 0 < T) (j : ℕ) : duration ((1/T)/(j+1)) j = 1/T := by
  unfold duration
  push_cast
  field_simp

end Bulk.Inshore
