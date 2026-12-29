module

public import Bulk.RotorDensity
public import Bulk.BatchGlue

/-! # From scalar prediction to observed tests on the physical fibers -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s o : X → ℝ}
    {z : Space} {u n m : ℕ} {p q H A : ℝ} {F : X → ℝ → ℝ} {f g : ℝ → ℝ}

variable {L : ℝ} {D : (Fin n → Space) → ℝ≥0∞} {W : ℝ≥0∞}

lemma based (z : Space) (hL : 0 < L) (n : ℕ) :
    ∃ o : (Fin n → Space) → ℝ, Measurable o ∧ Still (Orbit L) o ∧
      ∀ x, ∃ w, line z L x = o x + code z w := by
  refine ⟨center z L 0,measurable_center _ _ _,?_,?_⟩
  · rintro x _ ⟨σ,v,rfl⟩
    exact center_invariant z hL 0 ⟨σ,v⟩ x
  intro x
  refine ⟨fun i => ⌊Vector.level (Axes.basis i) L x⌋,?_⟩
  rw [center,sub_add_cancel,show Vector.level z L (0 : Fin n → Space) = 0 by simp [Vector.level],sub_zero]
  rfl

lemma Tax.pass (h : Tax z u (Orbit L) D (line z L) (ENNReal.ofReal p * ∫⁻ x, D x))
    (hL : 0 < L) (hz : Function.Injective (code z)) (hu : 1 ≤ u)
    (hd : Density D) (hp : 0 ≤ p) :
    Pass z u (Orbit L) (plain D) (line z L) p := by
  obtain ⟨o,ho,hi,he⟩ := based z hL n
  intro G hG
  have hc := h.enlarge hz hu hd (line_meas _ _) ho hi he hG
  rw [hd.mass,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (integral_nonneg hd.weight.nn)] at hc
  exact hc

lemma Tax.pay (h : Tax z u (Orbit L) D (line z L) W)
    (hL : 0 < L) (hz : Function.Injective (code z)) (hu : 1 ≤ u)
    (hd : Density D) (hW : W ≠ ⊤) (hf : Cost z u f)
    {g : (Fin n → Space) → ℝ} (hg : Measurable g) (hi : Still (Orbit L) g) :
    W ≤ ∫⁻ x, D x * ENNReal.ofReal (f (line z L x-g x)) := by
  obtain ⟨o,ho,hi',he⟩ := based z hL n
  have hc := h.enlarge hz hu hd (line_meas _ _) ho hi' he (hf.shift hg hi _)
  rw [loss_eq (a:=fun x => line z L x - g x) hd hf ((line_meas _ _).sub hg)]
  exact (ENNReal.ofReal_toReal hW).symm.trans_le (ENNReal.ofReal_le_ofReal hc)

end Bulk.Roll
