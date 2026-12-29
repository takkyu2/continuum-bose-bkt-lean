module

public import Bulk.TurnChain

/-! # The exchange bound on the original permutation after all integrations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Cut Limit

variable [NeZero X.N] {W : Mix n j}
    (hv : Measurable X.v) (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include hv hw


lemma comp_cutFlags (π : Perm (Fin n)) (V : Finset (Vertex X.N)) :
    Measurable fun u : Place n × Place n => cutFlags X W u.1 (u.2 ∘ π) V := by
  let g : Place n × Place n → Place n × Place n := fun u => (u.1,fun i => u.2 (π i))
  have hm : Measurable g := by
    unfold g
    fun_prop
  have hf : Measurable (fun u : Place n × Place n => cutFlags X W u.1 u.2 V) :=
    measurable_cutFlags hv hw V
  change Measurable ((fun u : Place n × Place n => cutFlags X W u.1 u.2 V) ∘ g)
  exact hf.comp hm

set_option maxHeartbeats 490000 in
lemma Demand.trace [NeZero n] (h : Good X H j) (hd : Demand X b m k p) (hT : 0 < T) (J : ℕ) :
    Claim b m k p (Turn.trace X W T J) := by
  let F := fun (A B : Place n) (π : Perm (Fin n)) V =>
    chain X j T J 1 A B * cutFlags X W A (B ∘ π) V
  have hm (π : Perm (Fin n)) (V) : Measurable fun u : Place n × Place n => F u.1 u.2 π V :=
    (measurable_chain hv j T J 1).mul
      (comp_cutFlags hv hw π V)
  rw [show Turn.trace X W T J = fun π V =>
    ∫⁻ A, ∫⁻ B, F A B π V ∂volume ∂cellVol X.L n from funext fun π => funext fun V =>
       trace_eq hv hT W J π V]
  refine Claim.integral_ae (f := fun A π V => ∫⁻ B, F A B π V)
    (fun π V => (hm π V).lintegral_prod_right') ?_
  filter_upwards [ae_cellVol X.L n] with A ha
  refine Claim.integral (f := F A) (fun π V => (hm π V).comp measurable_prodMk_left) ?_
  intro B
  exact (Demand.mix h hv hw hd ha B).mul (chain X j T J 1 A B)

lemma sum_trace (T : ℝ) (J : ℕ) (V : Finset (Vertex X.N)) :
    ∑ π, trace X W T J π V =
      ∫⁻ A, ∫⁻ B, restWeight X.v X.L T X.m J (j+1) B A *
        cutFlags X W A B V ∂volume ∂cellVol X.L n := by
  have hm (π : Perm (Fin n)) : Measurable fun u : Place n × Place n =>
      chain X j T J π u.1 u.2 * cutFlags X W u.1 u.2 V :=
    (measurable_chain hv j T J π).mul (measurable_cutFlags hv hw V)
  have h1 (π : Perm (Fin n)) : Measurable fun A : Place n =>
      ∫⁻ B, chain X j T J π A B * cutFlags X W A B V := (hm π).lintegral_prod_right'
  unfold trace
  rw [← lintegral_finsetSum _ fun π _ => h1 π]
  refine lintegral_congr fun A => ?_
  have h2 (π : Perm (Fin n)) : Measurable fun B : Place n =>
      chain X j T J π A B * cutFlags X W A B V := (hm π).comp measurable_prodMk_left
  rw [← lintegral_finsetSum _ fun π _ => h2 π]
  exact lintegral_congr fun B => (Finset.sum_mul _ (fun π => chain X j T J π A B) _).symm

end Bulk.Turn
