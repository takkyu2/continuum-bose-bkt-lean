module

public import Bulk.PinnedChain
public import Bulk.PinnedAtom
public import Bulk.SieveLong
public import Bulk.TurnRare

/-! # The exchange inequality and the flag law on an arbitrary winding event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
variable [NeZero X.N] {W : Mix n j} (D : Event)
    (hv : Measurable X.v) (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include hv hw

set_option maxHeartbeats 490000 in
lemma claim [NeZero n] (h : Good X H j) (hd : Demand X b m k p) (hT : 0 < T) (J : ℕ) :
    Claim b m k p (ptrace D X W T J) := by
  let F := fun (A B : Place n) (π : Perm (Fin n)) V =>
    pchain D X j T J 1 A B * cutFlags X W A (B ∘ π) V
  have hm (π : Perm (Fin n)) (V) : Measurable fun u : Place n × Place n => F u.1 u.2 π V :=
    (measurable_pchain (D := D) hv j T J 1).mul
      (comp_cutFlags hv hw π V)
  rw [show ptrace D X W T J = fun π V =>
    ∫⁻ A, ∫⁻ B, F A B π V ∂volume ∂cellVol X.L n from funext fun π => funext fun V =>
       ptrace_eq (D := D) hv hT W J π V]
  refine Claim.integral_ae (f := fun A π V => ∫⁻ B, F A B π V)
    (fun π V => (hm π V).lintegral_prod_right') ?_
  filter_upwards [ae_cellVol X.L n] with A ha
  refine Claim.integral (f := F A) (fun π V => (hm π V).comp measurable_prodMk_left) ?_
  intro B
  exact (Demand.mix h hv hw hd ha B).mul (pchain D X j T J 1 A B)


lemma atoms (J : ℕ) (T : ℝ) :
    Sieve.Atoms (fun V => ∑ π, ptrace D X W T J π V) := by
  let f := fun (π : Perm (Fin n)) (F : Finset (Vertex X.N)) (A B : Place n) =>
    pchain D X j T J π A B * atom X W A B F
  have hm (π F) : Measurable fun u : Place n × Place n => f π F u.1 u.2 :=
    (measurable_pchain (D := D) hv j T J π).mul (meas_atom hv hw F)
  refine ⟨fun F => ∑ π, ∫⁻ A, ∫⁻ B, f π F A B ∂volume ∂cellVol X.L n,fun V => ?_⟩
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hi (F) : Measurable fun A => ∫⁻ B, f π F A B := (hm π F).lintegral_prod_right'
  rw [← lintegral_finsetSum _ fun F _ => hi F]
  refine lintegral_congr fun A => ?_
  have ha (F) : Measurable (f π F A) := (hm π F).comp measurable_prodMk_left
  rw [← lintegral_finsetSum _ fun F _ => ha F]
  refine lintegral_congr fun B => ?_
  rw [atom_sum hv hw,Finset.mul_sum]

end Bulk.Pinned
