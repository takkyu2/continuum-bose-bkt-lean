module

public import Bulk.ShiftFilter

/-! # A small set of deleted coin assignments changes every Fourier norm by little -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate
open BoseGas2D.Gas.Phase

open Planar Currents
variable {X Δ : Type} [Fintype X] {D : X → Δ} {u : X → ℝ} {r : ℝ} {A : Finset X}
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
  {χ : X → Y → ℂ} {T : Y → ℂ} [DecidableEq Δ]

lemma damage [DecidableEq X] (hχ : ∀ x, Continuous (χ x))
    (ho : ∀ i j, ∫ y, χ i y * conj (χ j y) ∂ν = if i=j then 1 else 0)
    (hT : Measurable T) (hT1 : ∀ y, ‖T y‖ ≤ 1) (D : X → Δ)
    (hA : Fintype.card X ≤ A.card + Fintype.card X / 64) (u : X → ℝ) (t r : ℝ) :
    ‖wave (r*t) * readout ν T χ D (fun x => wave (u x*t)) -
      wave (r*t) * readout ν T χ D (kept u A t)‖ ≤ Fintype.card X / (4:ℝ) := by
  rw [← mul_sub,norm_mul,norm_wave,one_mul]
  refine (norm_integral_sub_le (D:=D) (by norm_num : (0:ℝ) < 1/4) hχ ho hT hT1
    (fun x => wave (u x*t)) (kept u A t)).trans ?_
  have h1 : ∑ x, ‖kept u A t x‖^2 ≤ (Fintype.card X:ℝ) := by
    rw [← show ∑ _ : X, (1:ℝ) = Fintype.card X by simp]
    refine sum_le_sum fun x _ => ?_
    unfold kept;split <;>simp [norm_wave]
  have h2 : ∑ x, ‖wave (u x*t) - kept u A t x‖^2 = (Aᶜ.card:ℝ) := by
    rw [← show ∑ _x ∈ Aᶜ, (1:ℝ) = Aᶜ.card by simp]
    rw [show Aᶜ = univ.filter (fun i => i ∉ A) by ext;simp,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A <;> simp [kept,hx,norm_wave]
  have h3 : (64:ℝ)*Aᶜ.card ≤ Fintype.card X := by
    exact_mod_cast (show 64*Aᶜ.card ≤ Fintype.card X by rw [card_compl];omega)
  rw [h2]
  simp only [norm_wave,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith

lemma mean_bound {ι : Type} [Fintype ι] [Nonempty ι] {c : ℂ} {f : ι → ℂ} {b : ℝ}
    (h : ∀ i, ‖c-f i‖ ≤ b) (hz : ∑ i, f i = 0) : ‖c‖ ≤ b := by
  have hp := Fintype.card_pos (α:=ι)
  have hw := (norm_sum_le univ (fun i => c-f i)).trans (sum_le_sum fun i _ => h i)
  rw [sum_sub_distrib,hz,sub_zero,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hw
  exact le_of_mul_le_mul_left hw (by positivity)

theorem Missing.bound [DecidableEq X] (h : Missing D u r A)
    (hχ : ∀ x, Continuous (χ x))
    (ho : ∀ i j, ∫ y, χ i y * conj (χ j y) ∂ν = if i=j then 1 else 0)
    (hT : Measurable T) (hT1 : ∀ y, ‖T y‖ ≤ 1)
    (hA : Fintype.card X ≤ A.card + Fintype.card X / 64)
    {c : ℂ} (hc : ∀ t : ℝ, wave (r*t)*readout ν T χ D (fun x => wave (u x*t)) = c) :
    ‖c‖ ≤ Fintype.card X / (4:ℝ) := by
  obtain ⟨ι,_,_,t,ht⟩ := h.filtered (ν:=ν) inferInstance hχ hT hT1
  refine mean_bound (fun i => ?_) ht
  rw [← hc (t i)]
  exact damage hχ ho hT hT1 D hA u _ _

end Bulk.RelayShift
