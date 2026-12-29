module

public import Bulk.CabinRoom

/-! # Exterior cost screened by the finite interaction range -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)


def focus (L r t : ℝ) (x z : Space) :=
  if torusNorm L (z-x) ≤ 3*r then (hop L (t+1) x z).toReal else 0

lemma focus_nn (L r t : ℝ) (x z : Space) : 0 ≤ focus L r t x z := by
  unfold focus;split
  · exact ENNReal.toReal_nonneg
  exact le_rfl

lemma measure_focus {Ω : Type*} [MeasurableSpace Ω] {f p : Ω → Space}
    (hf : Measurable f) (hp : Measurable p) (L r t : ℝ) :
    Measurable (fun z => focus L r t (f z) (p z)) :=
  Measurable.ite (measurableSet_le ((Choice.measurable_torusNorm L).comp (hp.sub hf)) measurable_const)
    (by fun_prop) measurable_const

lemma focus_cost (g : Guard v C R) (hL : 0 < L) (hr : R ≤ r) (ht : 0 ≤ t)
    (hx : torusNorm L (w-x) ≤ r) (l : ℕ) (z : Space)
    {μ : Measure (Paths n j)} (hp : ∀ᵐ P ∂μ, Inside L r x P)
    (i : Fin n) (u : Fin (j+1)) (hf : Blur L t B w μ (fun P => P i u)) :
    (∫⁻ P, potential v L l (P i u) z ∂μ) ≤ ENNReal.ofReal (C*B) * ENNReal.ofReal (focus L r t w z) := by
  unfold focus
  split
  next h =>
    rw [ENNReal.ofReal_toReal (show hop L (t+1) w z ≠ ∞ from pheat_ne_top hL (by positivity) _)]
    exact hf.cost g l z
  next h =>
    rw [ENNReal.ofReal_zero,mul_zero]
    refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [hp] with P hP
    have he := triangle L z (P i u) w
    rw [Choice.torusNorm_sub_comm L z (P i u)] at he
    have ha := triangle L (P i u) x w
    rw [Choice.torusNorm_sub_comm L x w] at ha
    have hs : R < torusNorm L (P i u-z) := by linarith [hP i u]
    simp [potential,g.far L _ hs]

end Bulk.Cabin
