module

public import Bulk.CabinCost
public import Bulk.CabinLow

/-! # Uniform insertion weight in a fixed exterior -/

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


def lump (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r : ℝ) (l : ℕ)
    (E : Paths m j) (x y : Space) :=
  ∫⁻ P, fac (-cost v L h l E P) ∂room ha L h r x y

lemma cheap (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (l : ℕ) (E : Paths m j) (P : Paths n j) :
    fac (-cost v L h l E P) ≤ 1 := by
  rw [← Basin.fac_zero,Basin.fac_le]
  exact neg_nonpos.mpr (cost_nn _ _ hh _ _ _)

lemma lump_upper (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞)
    (hh : 0 < h) (hl : 2*√(duration h a) < L) (r : ℝ)
    (l : ℕ) (E : Paths m j) (x y : Space) :
    lump ha v L h r l E x y ≤ ENNReal.ofReal (crest (duration h a)) := by
  have hL : 0 < L := lt_of_le_of_lt (by positivity) hl
  refine (lintegral_mono' (room_le ha L h r x y)
    (show (fun P => fac (-cost v L h l E P)) ≤ fun _ => 1 from fun P => cheap v L hh _ _ P)).trans ?_
  rw [lintegral_one,mass ha hL hh]
  exact cap hl (duration_pos hh a) le_rfl x y

def reward (s C A H : ℝ) := kept (portion s) (allowance C A H)

lemma reward_pos (s C A H : ℝ) : 0 < reward s C A H := kept_pos (portion_pos _) _

lemma lump_lower (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v) (g : Guard v C R)
    (hh : 0 < h) (hl : 2*√(duration h a) < L) (hr : R ≤ r)
    (hn : ((k+1:ℕ):ℝ)/√(duration h j) ≤ A)
    (hd : 0 ≤ D) (hd' : Canal.rate D ≤ portion s) (he : r = D*√(duration h a))
    (hy : torusNorm L (y-x) ≤ r) (hxy : torusNorm L (y-x) ≤ s*√(duration h a))
    (hx : hazard L h r (k+1) x E ≤ H) (hz : hazard L h r (k+1) y E ≤ H) (l : ℕ) :
    ENNReal.ofReal (reward s C A H * crest (duration h a)) ≤ lump ha v L h r l E x y := by
  have hm := stays ha hh hl hd hd' hxy
  rw [← he] at hm
  exact discount (cost_meas hv L h l E (k+1)) (cost_nn _ _ hh _ _)
    (portion_pos s) (allowance_nn g.pos (le_trans (by positivity) hn)
      ((hazard_nn hh _ _ _ _ _).trans hx)) (crest_pos (duration_pos hh a)) hm
    (cost_bound ha hv g hh hl hr hn hy hx hz l)

end Bulk.Cabin
