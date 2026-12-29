-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- The product disintegration here adapts LoopGasSplit to a marked path.
module

public import Gas.BathFlow
import BoseGas2D.Gas.LoopGas

/-! # A lower product bound for a marked interacting family and its complement -/

@[expose] public section
noncomputable section

open MeasureTheory Set Equiv
open scoped ENNReal

namespace BoseGas2D.Gas.Bath
open Disk LoopChain

variable {j n k : ℕ} {L ρ h : ℝ}

theorem disintegrate {ι κ S : Type} [Fintype ι] [Fintype κ] [MeasurableSpace S]
    (μ : ι ⊕ κ → Measure S) [∀ i, SigmaFinite (μ i)] {f : (ι ⊕ κ → S) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ w, f w ∂Measure.pi μ) =
      ∫⁻ u, ∫⁻ v, f (Sum.elim u v) ∂(Measure.pi fun i : κ => μ (Sum.inr i))
        ∂(Measure.pi fun a : ι => μ (Sum.inl a)) := by
  have hmp := measurePreserving_sumPiEquivProdPi_symm μ
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine (lintegral_prod _ (hf.comp (MeasurableEquiv.measurable _)).aemeasurable).trans ?_
  refine lintegral_congr fun u => lintegral_congr fun v => ?_
  refine congrArg f (funext fun i => ?_)
  cases i <;> rfl

def old (ρ L h : ℝ) (m j : ℕ) (σ : Perm (Fin n)) (H : W → ℝ≥0∞) :=
  ∫⁻ v, weight ρ L h m σ H v ∂Measure.pi fun _ => planeLegs L j

theorem boltz_split (ρ L h : ℝ) (m : ℕ) (u : Paths j k) (v : Paths j n) :
    boltz (E ρ L h m) (Sum.elim u v) =
    boltz (E ρ L h m) v * boltz (E ρ L h m) u *
      ENNReal.ofReal (Real.exp (-cross ρ L h m u v)) := by
  unfold boltz cross
  rw [pairSum_sum_elim (legEnergy_comm _ _ _ _)]
  rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem factor (hρ : 0 < ρ) (hL : 0 < L) (hh : 0 < h)
    (hn : (n:ℝ) ≤ 2*ρ*L^2) (m : ℕ) (σ : Perm (Fin n)) (H : W → ℝ≥0∞)
    (μ : Measure (Paths j k)) {A : Paths j k → ℝ≥0∞} (hA : Measurable A) :
    (∫⁻ u, A u * boltz (E ρ L h m) u ∂μ) * (entry j k h * old ρ L h m j σ H) ≤
      ∫⁻ u, ∫⁻ v, A u * flows L h σ H v * boltz (E ρ L h m) (Sum.elim u v)
        ∂(Measure.pi fun _ => planeLegs L j) ∂μ := by
  have hE := measurable_legEnergy (measurable_disk ρ) L h m j
  have hAm : Measurable fun u => A u * boltz (E ρ L h m) u := hA.mul (measurable_boltz hE)
  rw [← lintegral_mul_const _ hAm]
  refine lintegral_mono fun u => ?_
  have hf := weight_meas (j := j) ρ L h m σ H
  have ht := insert hρ hL hh hn m u hf (periodic_weight ρ L h m σ H)
    (translated_weight ρ L h m σ H)
  refine (mul_le_mul_right ht _).trans_eq ?_
  have hm : Measurable fun v : Paths j n =>
      weight ρ L h m σ H v * ENNReal.ofReal (Real.exp (-cross ρ L h m u v)) :=
    hf.mul (along ρ L h m u measurable_id).neg.exp.ennreal_ofReal
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun v => ?_
  rw [boltz_split, weight]
  ring

theorem old_one (ρ L h : ℝ) (m j : ℕ) (σ : Perm (Fin n)) :
    old ρ L h m j σ (fun _ => 1) =
      ∫⁻ v, links (jump L h) σ v * boltz (E ρ L h m) v ∂Measure.pi fun _ => planeLegs L j := by
  simp only [old,weight,flows_one]

end BoseGas2D.Gas.Bath
