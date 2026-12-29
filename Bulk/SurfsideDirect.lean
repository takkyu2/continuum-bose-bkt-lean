module

public import Bulk.SurfsideSever
public import Bulk.SurfsideAverage

/-! # Computing the two contributions to the cost of a midpoint contact -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surfside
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

open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)

def observe (ha : a+1 = 2*(j+1)) (v : Space → ℝ≥0∞) (L : ℝ) (l : ℕ) (z : Space)
    (P : Leg a) := potential v L l (P (pivot ha)) z

def toll (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (Q : Leg j) (x y : Space) :=
  bridge L h x y (fun P => ENNReal.ofReal (legEnergy v L h l P Q))

lemma energy_meas (hv : Measurable v) (L h : ℝ) (l : ℕ) (Q : Leg j) :
    Measurable fun P => ENNReal.ofReal (legEnergy v L h l P Q) :=
  (Anchor.apply₂ (measurable_legEnergy hv L h l j) measurable_id measurable_const).ennreal_ofReal

lemma divide_energy (ha : a+1 = 2*(j+1)) (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (P Q : Leg a) :
    legEnergy v L h l P Q =
      legEnergy v L h l (blocks ha P 0) (blocks ha Q 0) +
      legEnergy v L h l (blocks ha P 1) (blocks ha Q 1) := by
  let e := (finProdFinEquiv (m:=2) (n:=j+1)).trans (finCongr ha.symm)
  rw [legEnergy,← Equiv.sum_comp e,Fintype.sum_prod_type,Fin.sum_univ_two,mul_add]
  rfl

lemma direct (ha : a+1 = 2*(j+1)) (hv : Measurable v) (hL : 0 < L)
    (hh : 0 < h) (l : ℕ) (x y z : Space) (Q : Leg a) :
    bridge L h x y (fun P => observe ha v L l z P * ENNReal.ofReal (legEnergy v L h l P Q)) =
      ∫⁻ w in cell L, potential v L l w z *
        (toll v L h l (blocks ha Q 0) x w * hop L (duration h j) w y +
         hop L (duration h j) x w * toll v L h l (blocks ha Q 1) w y) := by
  let W := fun w => potential v L l w z
  let f (i : Fin 2) (P : Leg j) := ENNReal.ofReal (legEnergy v L h l P (blocks ha Q i))
  have hf (i) : Measurable (f i) := energy_meas hv _ _ _ _
  have hw : Measurable W := Anchor.apply₂ (potential_meas hv L l) measurable_id measurable_const
  have he (P : Leg a) : ENNReal.ofReal (legEnergy v L h l P Q) =
      f 0 (blocks ha P 0)+f 1 (blocks ha P 1) := by
    rw [divide_energy ha,ENNReal.ofReal_add (legEnergy_nonneg _ _ hh.le _ _ _)
      (legEnergy_nonneg _ _ hh.le _ _ _)]
  have hm : Measurable fun P : Leg a => LoopBounds.arc L h h y P *
      (observe ha v L l z P * f 0 (blocks ha P 0)) :=
    (arc_meas _ _ _ _).mul ((probe_meas hv L l (pivot ha) z).mul
      ((hf 0).comp ((measurable_pi_apply _).comp (Canal.blocks_meas (k:=1) ha))))
  have hm' : Measurable fun w => W w * (toll v L h l (blocks ha Q 0) x w * hop L (duration h j) w y) :=
    hw.mul ((bridge_meas (hf 0) L h x).mul (by fun_prop))
  have h₁ := sever ha (hf 0) (g:=fun _ => 1) measurable_const hw L h x y
  have h₂ := sever ha (f:=fun _ => 1) measurable_const (hf 1) hw L h x y
  simp only [one_mul,mul_one,Canal.mass hL hh] at h₁ h₂
  simp only [he,bridge,mul_add]
  erw [lintegral_add_left hm,lintegral_add_left hm']
  exact congrArg₂ (·+·) h₁ h₂

lemma at_middle (ha : a+1 = 2*(j+1)) (hv : Measurable v) (hL : 0 < L)
    (hh : 0 < h) (l : ℕ) (x y z : Space) :
    bridge L h x y (observe ha v L l z) =
      ∫⁻ w in cell L, potential v L l w z * (hop L (duration h j) x w * hop L (duration h j) w y) := by
  have hw : Measurable fun w => potential v L l w z :=
    Anchor.apply₂ (potential_meas hv L l) measurable_id measurable_const
  have h₁ := sever ha (f:=fun _ => 1) (g:=fun _ => 1) measurable_const measurable_const hw L h x y
  unfold observe
  simpa only [mul_one,Canal.mass hL hh,duration] using h₁

end Bulk.Surfside
