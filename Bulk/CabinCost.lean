module

public import Bulk.CabinScale
public import Bulk.CabinTangent

/-! # The total cost of confining and interacting with an arbitrary exterior -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}


def cost (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (E : Paths m j) (P : Paths n j) :=
  pairSum (legEnergy v L h l) P + outside v L h l E P

lemma cost_nn (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (l : ℕ) (E : Paths m j) (P : Paths n j) :
    0 ≤ cost v L h l E P :=
  add_nonneg (BoseGas2D.Gas.pairSum_nonneg (legEnergy_nonneg v L hh.le l) P)
    (outside_nn _ _ hh _ _ _)

lemma cost_meas (hv : Measurable v) (L h : ℝ) (l : ℕ) (E : Paths m j) (n : ℕ) :
    Measurable (cost v L h l E : Paths n j → ℝ) :=
  (measurable_pairSum hv L h l).add (outside_meas hv measurable_const measurable_id L h l)

lemma cost_bound (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v) (g : Guard v C R)
    (hh : 0 < h) (hl : 2*√(duration h a) < L) (hr : R ≤ r)
    (hn : ((k+1:ℕ):ℝ)/√(duration h j) ≤ A) (hy : torusNorm L (y-x) ≤ r)
    (hx : hazard L h r (k+1) x E ≤ H) (hz : hazard L h r (k+1) y E ≤ H) (l : ℕ) :
    (∫⁻ P, ENNReal.ofReal (cost v L h l E P) ∂room ha L h r x y) ≤
      ENNReal.ofReal (allowance C A H * crest (duration h a)) := by
  have hL : 0 < L := lt_of_le_of_lt (by positivity) hl
  have ht := duration_pos hh a
  have hb := duration_pos hh j
  have hp : 0 < duration h a / 2 := by positivity
  have h₁ := (lintegral_mono' (room_le ha L h r x y) le_rfl).trans (own ha hv g hh hl x y l)
  have h₂ := exterior hv g hL hr hh (crest_pos hp).le hy l (room_ae ha L h r x y)
    (room_smooth ha hh hp (lt_of_le_of_lt (by gcongr;linarith) hl) le_rfl r x y) E
  have hs := hazard_nn hh L r (k+1) x E
  have hs' := hazard_nn hh L r (k+1) y E
  have hc := g.pos
  have hp' := crest_pos hp
  have hj := tab_pos hc hb ht
  have ha' := Arc.rate_pos
  have hm : Measurable fun P : Paths (k+1) j => ENNReal.ofReal (pairSum (legEnergy v L h l) P) :=
    (measurable_pairSum hv L h l).ennreal_ofReal
  simp_rw [cost,ENNReal.ofReal_add
    (BoseGas2D.Gas.pairSum_nonneg (legEnergy_nonneg v L hh.le l) _) (outside_nn _ _ hh _ _ _)]
  rw [lintegral_add_left hm]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← ENNReal.ofReal_add (by unfold budget;positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (fees hc hb ht hn hs hs' hx hz)

end Bulk.Cabin
