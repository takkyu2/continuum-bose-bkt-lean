module

public import Bulk.AnchorDiag
public import Bulk.AnchorLimit

/-! # Charging an unordered endpoint permutation to two physical diagonal measures -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Anchor
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold
open Harbor Filter Topology

lemma price (hv : IsRepulsive v) (hL : 0 < L) (hb : 0 < b) (ht : 0 < t)
    (R D : ℝ) (O : Fin m → Space) (r p : ℕ) :
    (∑ τ : Perm (Fin (r+p)), pay (r:=r) (p:=p) L t R D O τ (wrap L (lifted v L b))) ≤
      ENNReal.ofReal (Canal.rate D)^r *
        Keel.both L (2*t) (Mast.Far L R 0 O) r p (Keel.diag v L b) := by
  have hw : Measurable (Function.uncurry (wrap (n:=r+p) L (lifted v L b))) :=
    (Half.heat hv hL hb _).2
  let F (τ : Perm (Fin (r+p))) (P : Vec Space r) (Q : Vec Space (r+p)) :=
    Harbor.charge L t R D O P Q * wrap L (lifted v L b) Q (Harbor.ends P Q ∘ τ)
  have hm (τ) : Measurable (Function.uncurry (F τ)) := by
    have he : Measurable (fun w : Vec Space r × Vec Space (r+p) => Harbor.ends w.1 w.2 ∘ τ) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp ends_meas
    exact (charge_meas _ _ _ _ _).mul (apply₂ hw measurable_snd he)
  rw [← diag_integral hL ht R D O (Keel.diag_meas hv hL hb (r+p))]
  have hi (τ) : Measurable (fun P => ∫⁻ Q, F τ P Q ∂Measure.pi fun _ => box L) :=
    (hm τ).lintegral_prod_right'
  change (∑ τ : Perm (Fin (r+p)), ∫⁻ P, ∫⁻ Q, F τ P Q ∂Measure.pi (fun _ => box L) ∂Measure.pi fun _ => box L) ≤ _
  rw [← lintegral_finsetSum _ (fun τ _ => hi τ)]
  refine lintegral_mono fun P => ?_
  have hp (τ) : Measurable (F τ P) := apply₂ (F:=F τ) (hm τ) (measurable_const (a:=P)) measurable_id
  rw [← lintegral_finsetSum _ (fun τ _ => hp τ)]
  refine lintegral_mono fun Q => ?_
  unfold F
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  change (∑ τ : Perm (Fin (r+p)), (Half.heat hv hL hb (r+p)).1 Q (Harbor.ends P Q ∘ τ)) ≤ _
  rw [Half.heat_bose]
  simpa only [one_mul,Keel.diag] using Pond.sym_trade hv hL hb (one_mul 1) Q (Harbor.ends P Q)

end Bulk.Anchor
