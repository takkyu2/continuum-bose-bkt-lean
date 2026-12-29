-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Adapted for repeated angular tests and uniform three-dimensional bounds.
module

public import Bulk.BatchRepeat
public import Bulk.PieceBoundsVariance
public import Bulk.PieceBoundsData

/-! # Conditioning on fixed spectators preserves angular payment -/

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

theorem IsSplit.with_cost {M : ℕ} (obs : Test M) [Fintype τ] [NeZero N] {e : Fin (m + 1) ⊕ τ ≃ Fin n} (hsp : IsSplit P e)
    (hP : IsPiece K M₁ s r₀ ν lam a P) (L ρ p : ℝ) {f : Mask N → ℝ}
    (hA : ∀ η, specWeight P e η ≠ 0 →
      ∀ g : (Fin (m + 1) → Space) → ℝ, Measurable g → (∀ y (σ : Equiv.Perm (Fin (m + 1)))
        (u : Fin (m + 1) → Fin 3 → ℤ), g (fun i => y (σ i) + period L (u i)) = g y) →
          ENNReal.ofReal (worstMean p (specFlag P e η) f) * ∫⁻ y, exclusionDensity L ρ (specLaw P e η) y ≤
            ∫⁻ y, exclusionDensity L ρ (specLaw P e η) y *
              ENNReal.ofReal (obs.pay (obs.score N s L (fun j => a (e (.inl j))) y - g y)))
    {g : (Fin n → Space) → ℝ} (hg : Measurable g) (hgi : ∀ y (σ : Equiv.Perm (Fin n))
      (u : Fin n → Fin 3 → ℤ), g (fun i => y (σ i) + period L (u i)) = g y) :
    ∑ F, P.mass L ρ F * ENNReal.ofReal (worstMean p F f) ≤
      ∫⁻ y, P.density L ρ y * ENNReal.ofReal (obs.pay (obs.score N s L a y - g y)) := by
  have hD := measurable_density hP L ρ
  have hm1 : Measurable fun y => P.density L ρ y * ENNReal.ofReal (worstMean p (P.flag y) f) :=
    hD.mul (measurable_flag_comp hP fun F => ENNReal.ofReal (worstMean p F f))
  have hm2 : Measurable fun y : Fin n → Space =>
      P.density L ρ y * ENNReal.ofReal (obs.pay (obs.score N s L a y - g y)) :=
    hD.mul (obs.meas.comp ((obs.measurable_score (N := N) s L _).sub hg)).ennreal_ofReal
  rw [sum_mass_mul hP L ρ fun F => ENNReal.ofReal (worstMean p F f), lintegral_glue e hm1,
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

namespace Bulk.Batch

open MeasureTheory Bulk.Cubic PieceBounds
open scoped ENNReal

variable {N n K M B b : ℕ} [NeZero N] {s r ν lam p : ℝ} {z : Space} {d : Fin 3}

theorem Layer.piece (H : Layer N K M B s r ν lam p)
    (hb : 1 ≤ b) (hz : |z d| ≤ 1/2)
    {a : Fin n → Fin 3 → ℤ} {P : Piece (Fin n) N} (hP : IsPiece K (B*b) s r ν lam a P)
    {g : (Fin n → Space) → ℝ} (hg : Measurable g) (hgi : ∀ y (σ : Equiv.Perm (Fin n))
      (u : Fin n → Fin 3 → ℤ), g (fun i => y (σ i) + period (N*s) (u i)) = g y) :
    ∑ F, P.mass (N*s) r F * ENNReal.ofReal (price M b p F z d) ≤
      ∫⁻ y, P.density (N*s) r y * ENNReal.ofReal
        ((Vector.angular M b z d hz).pay ((Vector.angular M b z d hz).score N s (N*s) a y - g y)) := by
  let obs := Vector.angular M b z d hz
  have hB : 1 ≤ B*b := Nat.mul_pos H.pos hb
  by_cases hf : P.free.Nonempty
  · obtain ⟨m,t,e,hsp⟩ := exists_isSplit P hf
    refine hsp.with_cost obs hP _ _ p (f:=obs.budget) (fun η hη g hg hgi => ?_) hg hgi
    obtain ⟨J,hJ,hJ'⟩ := hsp.exists_isChoiceData hP hB hη
    simp only [obs,angular_score]
    apply H.charge hz b hJ hJ' g hg
    rintro x _ ⟨σ,u,rfl⟩
    exact hgi x σ u
  · simp only [price,sum_mass_eq_zero hP hB hf _ _ p (f:=Vector.charge M b z d) obs.pos obs.erased,
      zero_le]

end Bulk.Batch
