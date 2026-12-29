-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Adapted for scalar costs on several batches of three-dimensional labels.
module

public import Bulk.RotorRepeat
public import Bulk.PieceBoundsVariance
public import Bulk.PieceBoundsData

/-! # Conditioning on fixed spectators preserves the payment for all groups -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PieceBounds

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open Bulk.Cubic
variable {τ : Type} {m n N K M₁ : ℕ} {P : Piece (Fin n) N} {s r₀ ν lam : ℝ}
  {a : Fin n → Fin 3 → ℤ}

theorem IsSplit.with_tariff {M : ℕ} (obs : Test M) [Fintype τ] [NeZero N] {e : Fin (m + 1) ⊕ τ ≃ Fin n} (hsp : IsSplit P e)
    (hP : IsPiece K M₁ s r₀ ν lam a P) (L ρ : ℝ) {charge : Finset (Vertex N) → ℝ}
    (hA : ∀ η, specWeight P e η ≠ 0 →
      ∀ g : (Fin (m + 1) → Space) → ℝ, Measurable g → (∀ y (σ : Equiv.Perm (Fin (m + 1)))
        (u : Fin (m + 1) → Fin 3 → ℤ), g (fun i => y (σ i) + period L (u i)) = g y) →
          ENNReal.ofReal (charge (specFlag P e η)) * ∫⁻ y, exclusionDensity L ρ (specLaw P e η) y ≤
            ∫⁻ y, exclusionDensity L ρ (specLaw P e η) y *
              ENNReal.ofReal (obs.pay (obs.score N s L (fun j => a (e (.inl j))) y - g y)))
    {g : (Fin n → Space) → ℝ} (hg : Measurable g) (hgi : ∀ y (σ : Equiv.Perm (Fin n))
      (u : Fin n → Fin 3 → ℤ), g (fun i => y (σ i) + period L (u i)) = g y) :
    ∑ F, P.mass L ρ F * ENNReal.ofReal (charge F) ≤
      ∫⁻ y, P.density L ρ y * ENNReal.ofReal (obs.pay (obs.score N s L a y - g y)) := by
  have hD := measurable_density hP L ρ
  have hm1 : Measurable fun y => P.density L ρ y * ENNReal.ofReal (charge (P.flag y)) :=
    hD.mul (measurable_flag_comp hP fun F => ENNReal.ofReal (charge F))
  have hm2 : Measurable fun y : Fin n → Space =>
      P.density L ρ y * ENNReal.ofReal (obs.pay (obs.score N s L a y - g y)) :=
    hD.mul (obs.meas.comp ((obs.measurable_score (N := N) s L _).sub hg)).ennreal_ofReal
  rw [sum_mass_mul hP L ρ fun F => ENNReal.ofReal (charge F), lintegral_glue e hm1,
    lintegral_glue e hm2]
  refine lintegral_mono fun η => ?_
  simp only [hsp.density_glue hP, (hsp.outside hP _ η).2.2]
  by_cases hη : specWeight P e η = 0
  · simp only [hη, zero_mul, le_refl]
  have hvar := hA η hη
  have hE : Measurable (exclusionDensity L ρ (specLaw P e η)) :=
    measurable_exclusionDensity_at L ρ (measurable_specLaw_at hP e η)
  have hgm : Measurable fun x : Fin (m + 1) → Space => g (glue e x η) - obs.score N s L (fun j => a (e (.inr j))) η :=
    (hg.comp (measurable_glue e measurable_id measurable_const)).sub_const _
  refine variance_at obs (G := fun x => obs.score N s L a (glue e x η) - g (glue e x η))
    (G' := fun x => obs.score N s L (fun j => a (e (.inl j))) x - (g (glue e x η) - obs.score N s L (fun j => a (e (.inr j))) η)) hE
    ((obs.measurable_score (N := N) s L _).sub hgm) (fun x => ?_) _ le_rfl
    (hvar (fun x => g (glue e x η) - obs.score N s L (fun j => a (e (.inr j))) η) hgm fun x σ u => ?_)
  · rw [sum_glue obs]
    ring
  · rw [glue_invariant e L hgi]

end Bulk.PieceBounds

namespace Bulk.Roll

open MeasureTheory Bulk.Cubic PieceBounds Batch
open scoped ENNReal

variable {N n K M B b l : ℕ} [NeZero N] {s r ν lam p a₀ : ℝ} {z : Space}

theorem piece (H : Layer N K M B s r ν lam p)
    (hb : 1 ≤ b) (ha : 0 ≤ a₀) (hz : Function.Injective (RelayShift.code z)) (hl : 1 ≤ l)
    {a : Fin n → Fin 3 → ℤ} {P : Piece (Fin n) N} (hP : IsPiece K (B*b) s r ν lam a P)
    {f : ℝ → ℝ} (hf : Short z (l*b) f)
    {g : (Fin n → Space) → ℝ} (hg : Measurable g) (hgi : ∀ y (σ : Equiv.Perm (Fin n))
      (u : Fin n → Fin 3 → ℤ), g (fun i => y (σ i) + period (N*s) (u i)) = g y) :
    ∑ F, P.mass (N*s) r F * ENNReal.ofReal ((floorMass M l p a₀ z F)^b) ≤
      ∫⁻ y, P.density (N*s) r y * ENNReal.ofReal (f (line z (N*s) y - g y)) := by
  let obs := probe M ha hf
  have hB : 1 ≤ B*b := Nat.mul_pos H.pos hb
  by_cases hfree : P.free.Nonempty
  · obtain ⟨m,t,e,hsp⟩ := exists_isSplit P hfree
    have hscore : f = obs.pay := rfl
    rw [hscore,← probe_score (N:=N) ha hf M s (N*s) a]
    refine hsp.with_tariff obs hP _ _ (charge:=fun F => (floorMass M l p a₀ z F)^b)
      (fun η hη g hg hgi => ?_) hg hgi
    obtain ⟨J,hJ,hJ'⟩ := hsp.exists_isChoiceData hP hB hη
    simp only [obs,probe_score]
    have hpass := packed H ha hz hl b hJ hJ'
    have hw : Laws (specLaw P e η) := ⟨hJ.measurable,hJ.finite⟩
    refine Pass.pay hpass (hw.density _ _) (line_meas _ _)
      (pow_nonneg (floor_nn H.rare ha _ _ _ _) _) hf.toCost hg ?_
    rintro x _ ⟨σ,u,rfl⟩
    exact hgi x σ u
  · let c := fun F : Finset (Vertex N) => ENNReal.ofReal ((floorMass M l p a₀ z F)^b)
    have he : c Finset.univ = 0 := by
      unfold c;rw [floor_univ H.rare ha hz hl,zero_pow (by omega),ENNReal.ofReal_zero]
    rw [sum_mass_mul hP _ _ c]
    simp only [density_mul_eq_zero (c:=c) hP hB hfree he,lintegral_zero,zero_le]

end Bulk.Roll
