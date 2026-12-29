module

public import Bulk.FjordMirror

/-! # Reflection of the free short-cycle cost -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fjord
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

def change (L : ℝ) (o : Space) (Y : Paths n j) : Paths n j :=
  fun i a => flip L o (Y i a)

lemma mp (hL : 0 < L) (o : Space) (n j : ℕ) :
    MeasurePreserving (change (n:=n) L o) (Measure.pi fun _ => cellLegs L j)
      (Measure.pi fun _ => cellLegs L j) :=
  measurePreserving_pi (fun _ => cellLegs L j) (fun _ => cellLegs L j)
    (fun _ => measurePreserving_pi (fun _ => box L) (fun _ => box L) (fun _ => preserved hL o))

omit [DecidableEq ι] in
lemma amount (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (hx : Related L o X X') (hy : Related L o Y Y') :
    amt (field (gas hv hL hh j) X') Y' = amt (field (gas hv hL hh j) X) Y :=
  sum_congr rfl fun i _ => sum_congr rfl fun l _ => energy _ _ _ (hy i) (hx l)

omit [DecidableEq ι] in
lemma invariant (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (q : ℕ)
    (hx : Related L o X X') :
    let G := gas hv hL hh j
    fee G q (field G X') = fee G q (field G X) := by
  intro G
  refine congrArg ENNReal.toReal (sum_congr rfl fun i _ => ?_)
  have hm : Measurable fun Z : Paths (i+1) j =>
      loop G i Z * hit (field G X') Z * fac (-amt (0:Leg j → ℝ) Z) :=
    ((loop_meas G _).mul (hit_meas (field_meas G _) _)).mul
      (fac_meas.comp (amt_meas (g:=0) measurable_const _).neg)
  unfold Littoral.cost
  erw [← (mp hL o (i+1) j).lintegral_comp hm]
  refine lintegral_congr fun Z => ?_
  have hz : Related L o Z (change L o Z) := fun _ _ => reduced ..
  simp only [loop,hit,G,density hv hL hh hz,amount hv hL hh hx hz,
    show ∀ W : Paths (i+1) j, amt (0:Leg j → ℝ) W = 0 by simp [amt]]

lemma weight (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (q : ℕ)
    (hx : Related L o Y Y') (z z' : Space) :
    paid (gas hv hL hh j) q n Y' z' = paid (gas hv hL hh j) q n Y z := by
  rw [paid,paid,pairs hv hL hh hx,invariant hv hL hh q hx]

lemma escape (s : ℝ) {Y Y' : Paths (k+1) j} (hy : Related L o Y Y') (hz : Mirror L o z z') :
    Canal.Escapes L s Y' z' ↔ Canal.Escapes L s Y z := by
  simp only [Canal.Escapes,dist hz (hy 0 0),dist (hy _ _) (hy 0 0)]

end Bulk.Fjord
