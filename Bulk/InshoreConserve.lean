module

public import Bulk.InshoreExpect

/-! # Conservation under a conditional replacement at a fixed label -/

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

lemma one_out {S : Type} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ]
    (i : Fin (n+1)) {f : (Fin (n+1) → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Y, f Y ∂Measure.pi (fun _ => μ) =
    ∫⁻ A : Fin n → S, ∫⁻ P, f (i.insertNth P A) ∂μ ∂Measure.pi (fun _ => μ) := by
  let ν := fun _ : Fin (n+1) => μ
  have h := (measurePreserving_piFinSuccAbove ν i).symm
  have hm := hf.comp h.measurable
  simp only [Function.comp_def] at hm
  rw [← h.lintegral_comp hf,lintegral_prod_symm _ hm.aemeasurable]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,ν]

lemma split_at (i : Fin (n+1)) {f : Paths (n+1) j → ℝ≥0∞} (hf : Measurable f) (L : ℝ) :
    ∫⁻ Y, f Y ∂Measure.pi (fun _ => cellLegs L j) =
    ∫⁻ A : Paths n j, ∫⁻ x, ∫⁻ W : Fin j → Space, f (i.insertNth (Fin.cons x W) A)
      ∂Measure.pi (fun _ => box L) ∂box L ∂Measure.pi (fun _ => cellLegs L j) := by
  rw [one_out _ i hf]
  refine lintegral_congr fun A => ?_
  refine Unfold.lintegral_pi_cons (fun _ => box L) (hf.comp ?_)
  refine Measurable.of_eval fun a => ?_
  cases a using Fin.succAboveCases i
  · simp only [Fin.insertNth_apply_same];exact measurable_id
  · simp only [Fin.insertNth_apply_succAbove];exact measurable_const

lemma replace (i : Fin (n+1)) (A : Paths n j) (P Q : Leg j) :
    update (i.insertNth P A : Fin (n+1) → Leg j) i Q = (i.insertNth Q A : Fin (n+1) → Leg j) := by
  funext a
  cases a using Fin.succAboveCases i <;> simp

lemma averaged (hv : Measurable v) (L h : ℝ) (l : ℕ) (π : Perm (Fin n))
    (i : Fin n) (Y : Paths n j) (hF : Measurable F) :
    (∫⁻ W : Fin j → Space,
      Harbor.full v L h l π (update Y i (Fin.cons (Y i 0) W)) *
        F (update Y i (Fin.cons (Y i 0) W)) ∂Measure.pi fun _ => box L) =
      fixed v L h l π i Y * pay v L h l π i F Y := by
  have hm : Measurable fun P : Leg j => LoopBounds.arc L h h (Y (π i) 0) P *
      (fac (-exposure v L h l i Y P) * F (update Y i P)) :=
    (arc_meas L h _ _).mul ((fac_meas.comp
      (exposure_meas hv (measurable_const (a:=Y)) measurable_id L h l i).neg).mul
      (hF.comp (update_meas measurable_const measurable_id i)))
  erw [pay,bridge,← lintegral_const_mul _ hm,Canal.start _ _ (measurable_const.mul hm)]
  refine lintegral_congr fun W => ?_
  rw [full_split v L h l π i Y (Fin.cons_zero ..)]
  simp only [Pi.mul_apply,mul_assoc]

lemma expect_eq (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (l : ℕ) (π : Perm (Fin n))
    (i : Fin n) (Y : Paths n j) (hF : Measurable F) :
    pay v L h l π i (expect v L h l π i F) Y = pay v L h l π i F Y := by
  have hm : Measurable fun P : Leg j => LoopBounds.arc L h h (Y (π i) 0) P *
      (fac (-exposure v L h l i Y P) * expect v L h l π i F (update Y i P)) :=
    (arc_meas L h _ _).mul ((fac_meas.comp
      (exposure_meas hv (measurable_const (a:=Y)) measurable_id L h l i).neg).mul
      ((expect_meas hv L h l π i hF).comp (update_meas measurable_const measurable_id i)))
  have h₀ : Measurable fun P : Leg j => LoopBounds.arc L h h (Y (π i) 0) P *
      (fac (-exposure v L h l i Y P) * 1) :=
    (arc_meas L h _ _).mul ((fac_meas.comp
      (exposure_meas hv (measurable_const (a:=Y)) measurable_id L h l i).neg).mul measurable_const)
  have hp := (pay_pos v hL hh l π i Y).ne'
  have hf := ne_top_of_le_ne_top (pheat_ne_top hL (duration_pos hh j) _) (pay_le v hL hh l π i Y)
  refine Eq.trans (b:=expect v L h l π i F Y * pay v L h l π i (fun _ => 1) Y)
    ?_ (ENNReal.div_mul_cancel hp hf)
  erw [pay,bridge,Canal.start _ _ hm,pay,bridge,← lintegral_const_mul _ h₀,
    Canal.start _ _ (measurable_const.mul h₀)]
  refine lintegral_congr fun W => ?_
  rw [expect_update v L h l π i F Y (Fin.cons_zero ..)]
  simp only [Pi.mul_apply,mul_one]
  ring

lemma preserve (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (l : ℕ) (π : Perm (Fin n))
    (i : Fin n) (hF : Measurable F) :
    (∫⁻ Y, Harbor.full v L h l π Y * expect v L h l π i F Y ∂Measure.pi fun _ => cellLegs L j) =
     ∫⁻ Y, Harbor.full v L h l π Y * F Y ∂Measure.pi fun _ => cellLegs L j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h₀ := Harbor.full_meas hv L h l j π
    have h₁ := expect_meas hv L h l π i hF
    erw [split_at i (h₀.mul h₁),split_at i (h₀.mul hF)]
    refine lintegral_congr fun A => lintegral_congr fun x => ?_
    let Y : Fin (n+1) → Leg j := i.insertNth (fun _ : Fin (j+1) => x) A
    have he : Y i 0 = x := by simp [Y]
    have ht (P : Leg j) : update Y i P = i.insertNth P A := replace ..
    have ha := (averaged hv L h l π i Y h₁).trans
      ((congrArg (_ * ·) (expect_eq hv hL hh l π i Y hF)).trans (averaged hv L h l π i Y hF).symm)
    simp only [he,ht] at ha
    exact ha

end Bulk.Inshore
