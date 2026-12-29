module

public import Bulk.BeaconCut
import BoseGas2D.Gas.LoopGasSplit

/-! # Pass the comparison through the uncut remainder of the period -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}
open Cut Limit
variable {T : ℝ} [NeZero X.N] {W : Mix n j}

def total (X : Par) [NeZero X.N] (W : Mix n j) (T : ℝ) (J : ℕ) : Data n X.N :=
  fun π V => ∫⁻ A, ∫⁻ B, chain X j T J π A B * cutSum X W A B π V ∂volume ∂cellVol X.L n

lemma total_eq (hv : Measurable X.v) (hT : 0 < T) (W : Mix n j) (J : ℕ)
    (π : Perm (Fin n)) (V : Reading X.N) :
    total X W T J π V =
      ∫⁻ A, ∫⁻ B, chain X j T J 1 A B * cutSum X W A (B ∘ π) π V ∂volume ∂cellVol X.L n := by
  refine lintegral_congr fun A => ?_
  have ht := BoseGas2D.Gas.lintegral_comp_relabel (ν := (volume : Measure Space)) π
    (fun B => chain X j T J π A B * cutSum X W A B π V)
  simp_rw [chain_comp hv hT] at ht
  exact ht.symm


variable {R : Setting}
  (hv : Measurable X.v) (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include hv hw

lemma comp_cut (π : Perm (Fin n)) (l : Reading X.N) :
    Measurable fun u : Place n × Place n => cutSum X W u.1 (u.2 ∘ π) π l := by
  let g : Place n × Place n → Place n × Place n := fun u => (u.1,fun i => u.2 (π i))
  have hm : Measurable g := by
    unfold g
    fun_prop
  have hf : Measurable (fun u : Place n × Place n => cutSum X W u.1 u.2 π l) :=
    cut_meas hv hw π l
  change Measurable ((fun u : Place n × Place n => cutSum X W u.1 u.2 π l) ∘ g)
  exact hf.comp hm

set_option maxHeartbeats 490000 in
lemma Fits.trace_estimate [NeZero n] (h : Fits X R H j) (hT : 0 < T) (J : ℕ) :
    Estimate X R (total X W T J) := by
  let F := fun (A B : Place n) (π : Perm (Fin n)) V =>
    chain X j T J 1 A B * cutSum X W A (B ∘ π) π V
  have hm (π : Perm (Fin n)) (V) : Measurable fun u : Place n × Place n => F u.1 u.2 π V :=
    (measurable_chain hv j T J 1).mul
      (comp_cut hv hw π V)
  rw [show total X W T J = fun π V =>
    ∫⁻ A, ∫⁻ B, F A B π V ∂volume ∂cellVol X.L n from funext fun π => funext fun V =>
       total_eq hv hT W J π V]
  refine Estimate.integral_ae (f := fun A π V => ∫⁻ B, F A B π V)
    (fun π V => (hm π V).lintegral_prod_right') ?_
  filter_upwards [ae_cellVol X.L n] with A ha
  refine Estimate.integral (f := F A) (fun π V => (hm π V).comp measurable_prodMk_left) ?_
  intro B
  exact (Fits.mix hv hw h ha B).mul (chain X j T J 1 A B)

lemma sum_count (T : ℝ) (J : ℕ) :
    ∑ π, total X W T J π .count =
      ∫⁻ A, ∫⁻ B, restWeight X.v X.L T X.m J (j+1) B A *
        cutSum X W A B 1 .count ∂volume ∂cellVol X.L n := by
  have hm (π : Perm (Fin n)) : Measurable fun u : Place n × Place n =>
      chain X j T J π u.1 u.2 * cutSum X W u.1 u.2 1 .count :=
    (measurable_chain hv j T J π).mul (cut_meas hv hw 1 .count)
  have h1 (π : Perm (Fin n)) : Measurable fun A : Place n =>
      ∫⁻ B, chain X j T J π A B * cutSum X W A B 1 .count := (hm π).lintegral_prod_right'
  unfold total
  change (∑ π, ∫⁻ A, ∫⁻ B, chain X j T J π A B * cutSum X W A B 1 .count ∂volume ∂cellVol X.L n) = _
  rw [← lintegral_finsetSum _ fun π _ => h1 π]
  refine lintegral_congr fun A => ?_
  have h2 (π : Perm (Fin n)) : Measurable fun B : Place n =>
      chain X j T J π A B * cutSum X W A B 1 .count := (hm π).comp measurable_prodMk_left
  rw [← lintegral_finsetSum _ fun π _ => h2 π]
  exact lintegral_congr fun B => (Finset.sum_mul _ (fun π => chain X j T J π A B) _).symm

end Bulk.Turn.Beacon
