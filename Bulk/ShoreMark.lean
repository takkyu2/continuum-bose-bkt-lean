module

public import Bulk.ShoreTotal

/-! # A label selected by the local short-cycle mass -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset BoseGas2D.Gas
open BoseGas2D.Gas.Tag (sector relabel card_block)
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {f : S → ℝ} {a b t : ℝ} {B n i k : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def gate (a y : ℝ) : ℝ≥0∞ := if a ≤ y then 1 else 0

lemma gate_meas (a : ℝ) : Measurable (gate a) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

def dens (M : S → S → ℝ≥0∞) (E : S → S → ℝ) (π : Perm ι) (w : ι → S) :=
  links M π w * ENNReal.ofReal (Real.exp (-pairSum E w))

lemma dens_meas (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (π : Perm ι) : Measurable (dens M E π) :=
  (measurable_links hM π).mul ((measurable_pairSum hE).neg.exp.ennreal_ofReal)

def mass (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ)
    (B : ℕ) (f : S → ℝ) (a : ℝ) (π : Perm ι) : ℝ≥0∞ :=
  ∫⁻ w, dens M E π w * gate a (total B f π w) ∂(Measure.pi fun _ => ν)

def mark (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ)
    (B : ℕ) (f : S → ℝ) (a : ℝ) (x : ι) (π : Perm ι) : ℝ≥0∞ :=
  ∫⁻ w, dens M E π w * gate a (total B f π w) * ENNReal.ofReal (score B f π x w)
    ∂(Measure.pi fun _ => ν)

lemma mark_map (e : ι ≃ κ) (π : Perm ι) (x : ι) :
    mark ν M E B f a (e x) (e.permCongr π) = mark ν M E B f a x π := by
  rw [mark,mark,← lintegral_comp_relabel e]
  refine lintegral_congr fun w => ?_
  rw [total_map,score_map,dens,dens,links_permCongr,pairSum_comp]

lemma mark_cap (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hf : Measurable f) (hf₀ : ∀ y, 0 ≤ f y) (π : Perm ι) :
    ENNReal.ofReal a * mass ν M E B f a π ≤ ∑ x, mark ν M E B f a x π := by
  have hm := (dens_meas hM hE π).mul ((gate_meas a).comp (total_meas hf B π))
  unfold mark mass
  erw [← lintegral_const_mul _ hm,← lintegral_finsetSum _ (fun x _ => hm.mul
    (score_meas hf B π x).ennreal_ofReal)]
  refine lintegral_mono fun w => ?_
  try simp only [Pi.mul_apply,Function.comp_apply]
  rw [← mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ score B f π i w by
    unfold score; split; exact hf₀ _; exact le_rfl),mul_comm]
  by_cases h : a ≤ total B f π w
  · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h) _
  · simp [gate,h]

end Bulk.Shore
