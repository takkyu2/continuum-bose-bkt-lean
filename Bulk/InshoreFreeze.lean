module

public import Bulk.InshoreCost
public import Bulk.RareArmsSlab
public import Bulk.CabinPair

/-! # Freezing all other paths and the endpoints of one leg -/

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


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

def exposure (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ)
    (i : Fin n) (Y : Paths n j) (P : Leg j) :=
  ∑ a ∈ univ.erase i, legEnergy v L h l P (Y a)

lemma exposure_eq (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ)
    (i : Fin n) (Y : Paths n j) (P : Leg j) :
    RareArms.oneSum (legEnergy v L h l) i Y P = exposure v L h l i Y P := by
  have he : univ.erase i = univ.filter (fun a => a ≠ i) := by ext a;simp
  rw [exposure,he,sum_filter,RareArms.oneSum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a = i
  · simp [ha]
  rw [ite_eq_right ha,ite_eq_left ha,legEnergy_comm v L h l (Y a) P]
  ring

lemma exposure_nn (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (l : ℕ) (i : Fin n)
    (Y : Paths n j) (P : Leg j) : 0 ≤ exposure v L h l i Y P :=
  sum_nonneg fun _ _ => legEnergy_nonneg _ _ hh.le _ _ _

lemma exposure_meas {Ω : Type} [MeasurableSpace Ω] {f : Ω → Paths n j} {g : Ω → Leg j}
    (hv : Measurable v) (hf : Measurable f) (hg : Measurable g) (L h : ℝ) (l : ℕ) (i : Fin n) :
    Measurable fun x => exposure v L h l i (f x) (g x) :=
  measurable_fun_sum _ fun a _ => (measurable_legEnergy hv L h l j).comp (f:=fun x => (g x,f x a))
    (hg.prodMk ((measurable_pi_apply a).comp hf))

lemma update_meas {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    {f : Ω → (Fin n → S)} {g : Ω → S} (hf : Measurable f) (hg : Measurable g) (i : Fin n) :
    Measurable fun x => update (f x) i (g x) := by
  refine Measurable.of_eval fun a => ?_
  by_cases ha : a = i
  · simpa only [ha,Function.update_self] using hg
  simpa only [Function.update_of_ne ha,Function.comp_def] using (measurable_pi_apply a).comp hf

lemma exposure_update (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (i : Fin n)
    (Y : Paths n j) (P Q : Leg j) :
    exposure v L h l i (update Y i Q) P = exposure v L h l i Y P := by
  exact sum_congr rfl fun a ha => by rw [Function.update_of_ne (mem_erase.mp ha).1]

lemma first_update (Y : Paths n j) (i a : Fin n) (hp : P 0 = Y i 0) :
    update Y i P a 0 = Y a 0 := by
  by_cases h : a = i
  · simpa [h] using hp
  rw [Function.update_of_ne h]

def fixed (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    (Y : Paths n j) :=
  (∏ a ∈ univ.erase i, LoopBounds.arc L h h (Y (π a) 0) (Y a)) *
    fac (-RareArms.restSum (legEnergy v L h l) i Y)

lemma full_split (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    (Y : Paths n j) (hp : P 0 = Y i 0) :
    Harbor.full v L h l π (update Y i P) =
    fixed v L h l π i Y * (LoopBounds.arc L h h (Y (π i) 0) P * fac (-exposure v L h l i Y P)) := by
  rw [Harbor.full,Shore.dens,RareArms.pairSum_update,exposure_eq,neg_add]
  have he : links (blockKernel (hop L h)) π (update Y i P) =
      (∏ a ∈ univ.erase i, LoopBounds.arc L h h (Y (π a) 0) (Y a)) * LoopBounds.arc L h h (Y (π i) 0) P := by
    rw [links,← prod_erase_mul _ _ (mem_univ i)]
    simp_rw [blockKernel_eq_arc,first_update Y i _ hp,Function.update_self]
    exact congrArg (· * _) (prod_congr rfl fun a ha => by
      rw [Function.update_of_ne (mem_erase.mp ha).1])
  rw [he,fixed]
  unfold fac
  rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

end Bulk.Inshore
