module

public import Bulk.BreakersFree

/-! # Returning from free probes to the conditional interacting distribution -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Breakers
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


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

open Surfside
open Lagoon (turns)
variable {W : (i : ℕ) → Paths (i+1) j → ℝ≥0∞} {f : Leg j → ℝ≥0∞}

variable {J : Finset (Fin n)} {μ : Measure (Leg j)} {ξ γ : ℝ}

lemma expect_le (v : Space → ℝ≥0∞) (hL : 0 < L) (hh : 0 < h) (l : ℕ)
    (π : Perm (Fin n)) (i : Fin n) (Y : Paths n j)
    (hf : ∀ Z, F Z ≤ U) (hU : U ≠ ∞) : expect v L h l π i F Y ≤ U := by
  have hp := pay_pos v hL hh l π i Y
  have hm := ne_top_of_le_ne_top (pheat_ne_top hL (duration_pos hh j) _)
    (pay_le v hL hh l π i Y)
  apply (ENNReal.mul_le_mul_iff_left hp.ne' hm).mp
  rw [normalize v hL hh l π i F Y,Inshore.pay,Inshore.pay,bridge,bridge,
    ← lintegral_const_mul' _ _ hU]
  refine lintegral_mono fun P => ?_
  simp only [mul_one]
  refine (mul_le_mul_right (mul_le_mul_right (hf (update Y i P)) _) _).trans_eq ?_
  ring

lemma pay_free (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (l : ℕ) (π : Perm (Fin n))
    (i : Fin n) (Y : Paths n j) (he : ∀ P, F (update Y i P) = f P) :
    Inshore.pay v L h l π i F Y ≤ bridge L h (Y i 0) (Y (π i) 0) f := by
  refine lintegral_mono fun P => mul_le_mul_right ?_ _
  simp only [he]
  exact mul_le_of_le_one_left' (by
    rw [← fac_zero,fac_le]
    exact neg_nonpos.mpr (exposure_nn _ _ hh _ _ _ _))

lemma charged (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (l : ℕ) (π : Perm (Fin n))
    (i : Fin n) (Y : Paths n j) (hf : ∀ Z, F Z ≤ U) (hU : U ≠ ∞)
    (he : ∀ P, F (update Y i P) = f P)
    (hr : torusNorm L (Y (π i) 0 - Y i 0) ≤ H*√(duration h j)) (M : ℝ) :
    (ENNReal.ofReal (1+M+1) * ENNReal.ofReal (2*portion H*crest (duration h j))) *
        expect v L h l π i F Y ≤
      fac (1+M)*bridge L h (Y i 0) (Y (π i) 0) f +
        bridge L h (Y i 0) (Y (π i) 0) (fun P => ENNReal.ofReal (exposure v L h l i Y P)) * U := by
  have hs := tangent (F:=fun _ => 1) (G:=fun _ => 1) hv.measurable hh L l π i Y
    measurable_const (fun _ => rfl) M
  simp only [Canal.mass hL hh,damage,one_mul] at hs
  refine (mul_le_mul_left ((mul_le_mul_right (reach hL (duration_pos hh j) hr) _).trans hs)
    _).trans ?_
  rw [add_mul,mul_assoc (fac _),mul_comm (Inshore.pay ..),normalize v hL hh]
  exact add_le_add (mul_le_mul_right (pay_free v L hh l π i Y he) _)
    (mul_le_mul_right (expect_le v hL hh l π i Y hf hU) _)

lemma billed (fr : Frame v C R L h d b δ j) (hd : 0 < d)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (π : Perm (Fin n)) (i : Fin n) (Y : Paths n j)
    (hr : torusNorm L (Y (π i) 0 - Y i 0) ≤ H*√(duration h j)) (M : ℝ) :
    let l := Kernel.cutoff fr.good fr.box
    let G := gas fr.good fr.box fr.step j
    (ENNReal.ofReal (1+M+1) * ENNReal.ofReal (2*portion H*crest (duration h j))) *
        expect v L h l π i (count G q i) Y ≤
      fac (1+M)*bridge L h (Y i 0) (Y (π i) 0) (risk v L h l (law G q Y i)) +
        bridge L h (Y i 0) (Y (π i) 0) (fun P => ENNReal.ofReal (exposure v L h l i Y P)) *
          ENNReal.ofReal (2*d*(duration h j*strength v)) :=
  charged fr.good fr.box fr.step _ π i Y (count_le fr.good fr.box fr.step hd hc i)
    ENNReal.ofReal_ne_top (redraw _ q i Y) hr M

end Bulk.Breakers
