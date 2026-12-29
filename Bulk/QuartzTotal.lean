module

public import Bulk.BeaconBound
public import Bulk.PinnedTrace
public import Bulk.PinnedRaw
import BoseGas2D.Gas.LoopGasSplit

/-! # The paid comparison with the uncut path restricted to a winding event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quartz
open MeasureTheory Set Classical Block Route Survive Turn Turn.Beacon Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}
open Cut Limit
open scoped Nat
variable [NeZero X.N] {W : Mix n j}

def total (D : Event) (X : Par) [NeZero X.N] (W : Mix n j) (T : ℝ) (J : ℕ) : Data n X.N :=
  fun π V => ∫⁻ A, ∫⁻ B, pchain D X j T J π A B * cutSum X W A B π V ∂volume ∂cellVol X.L n

lemma total_eq (D : Event) (hv : Measurable X.v) (hT : 0 < T) (W : Mix n j) (J : ℕ)
    (π : Perm (Fin n)) (V : Reading X.N) :
    total D X W T J π V =
      ∫⁻ A, ∫⁻ B, pchain D X j T J 1 A B * cutSum X W A (B ∘ π) π V ∂volume ∂cellVol X.L n := by
  refine lintegral_congr fun A => ?_
  have ht := BoseGas2D.Gas.lintegral_comp_relabel (ν := (volume : Measure Space)) π
    (fun B => pchain D X j T J π A B * cutSum X W A B π V)
  simp_rw [pchain_comp (D:=D) hv hT] at ht
  exact ht.symm


variable {R : Setting}
  (hv : Measurable X.v) (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))



variable (D : Event)
include hv hw
set_option maxHeartbeats 490000 in
lemma trace_estimate [NeZero n] (h : Fits X R H j) (hT : 0 < T) (J : ℕ) :
    Estimate X R (total D X W T J) := by
  let F := fun (A B : Place n) (π : Perm (Fin n)) V =>
    pchain D X j T J 1 A B * cutSum X W A (B ∘ π) π V
  have hm (π : Perm (Fin n)) (V) : Measurable fun u : Place n × Place n => F u.1 u.2 π V :=
    (measurable_pchain (D:=D) hv j T J 1).mul
      (comp_cut hv hw π V)
  rw [show total D X W T J = fun π V =>
    ∫⁻ A, ∫⁻ B, F A B π V ∂volume ∂cellVol X.L n from funext fun π => funext fun V =>
       total_eq D hv hT W J π V]
  refine Estimate.integral_ae (f := fun A π V => ∫⁻ B, F A B π V)
    (fun π V => (hm π V).lintegral_prod_right') ?_
  filter_upwards [ae_cellVol X.L n] with A ha
  refine Estimate.integral (f := F A) (fun π V => (hm π V).comp measurable_prodMk_left) ?_
  intro B
  exact (Fits.mix hv hw h ha B).mul (pchain D X j T J 1 A B)

lemma total_pairs (h : Good X H j) (ha : 0 ≤ X.α) (ha' : X.α ≤ 1) (T : ℝ) (J : ℕ)
    (π : Perm (Fin n)) :
    total D X W T J π .pairs ≤ ptrace D X W T J π ∅ * ENNReal.ofReal (pairCost X π) := by
  unfold total ptrace
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun A => ?_
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun B => ?_
  rw [mul_assoc]
  exact mul_le_mul_right (cut_pairs hv hw h ha ha' A B π) _

end Bulk.Quartz
