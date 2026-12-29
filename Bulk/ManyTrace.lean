module

public import Bulk.ManyMix
public import Bulk.PinnedTrace

/-! # Rank statistics — Winding-restricted trace inequality before taking the cut limit -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Many

open Flock (ranked ranked_nn powerR_sum ProgramR)
open Surge
variable {zRank : ℕ} [NeZero zRank]

open MeasureTheory Set Classical Block Route Survive Turn Pinned
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
variable [NeZero X.N] {W : Mix n j} (D : Event)
    (hv : Measurable X.v) (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include hv hw

set_option maxHeartbeats 490000 in
lemma invoice [NeZero n] (h : Good X H j) (hd : Precise zRank X b m k p) (hT : 0 < T) (J : ℕ) :
    Ruling zRank b m k p (ptrace D X W T J) := by
  let F := fun (A B : Place n) (π : Perm (Fin n)) V =>
    pchain D X j T J 1 A B * cutFlags X W A (B ∘ π) V
  have hm (π : Perm (Fin n)) (V) : Measurable fun u : Place n × Place n => F u.1 u.2 π V :=
    (measurable_pchain (D := D) hv j T J 1).mul
      (comp_cutFlags hv hw π V)
  rw [show ptrace D X W T J = fun π V =>
    ∫⁻ A, ∫⁻ B, F A B π V ∂volume ∂cellVol X.L n from funext fun π => funext fun V =>
       ptrace_eq (D := D) hv hT W J π V]
  refine Ruling.integral_ae (f := fun A π V => ∫⁻ B, F A B π V)
    (fun π V => (hm π V).lintegral_prod_right') ?_
  filter_upwards [ae_cellVol X.L n] with A ha
  refine Ruling.integral (f := F A) (fun π V => (hm π V).comp measurable_prodMk_left) ?_
  intro B
  exact (Precise.mix h hv hw hd ha B).mul (pchain D X j T J 1 A B)

end Bulk.Many
