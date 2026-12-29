module

public import Bulk.AnchorCost

/-! # Reduction to the mesh kernel on the two lists of endpoints -/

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

def pay (L t R D : ℝ) (O : Fin m → Space) (τ : Perm (Fin (r+p))) (B : Inlet.Map (r+p)) :=
  ∫⁻ P : Vec Space r, ∫⁻ Q, Harbor.charge L t R D O P Q * B Q (Harbor.ends P Q ∘ τ)
    ∂Measure.pi (fun _ => box L) ∂Measure.pi fun _ => box L

lemma interchange (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (l j : ℕ)
    {F : Vec Space r → Vec Space n → ℝ≥0∞} {G : Vec Space r → Vec Space n → Vec Space n}
    (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G)) :
    (∫⁻ W : Paths n j, ∫⁻ P : Vec Space r, F P (Harbor.head W) * Harbor.gas v L h l W (G P (Harbor.head W))
      ∂Measure.pi (fun _ => box L) ∂Measure.pi fun _ => cellLegs L j) =
    ∫⁻ P : Vec Space r, ∫⁻ Q, F P Q * wrap L (Half.steps v L h l j) Q (G P Q)
      ∂Measure.pi (fun _ => box L) ∂Measure.pi fun _ => box L := by
  let H (W : Paths n j) (P : Vec Space r) := F P (Harbor.head W) * Harbor.gas v L h l W (G P (Harbor.head W))
  have ha : Measurable (fun w : Paths n j × Vec Space r => Harbor.head w.1) :=
    (head_meas _ _).comp measurable_fst
  have hm : Measurable (Function.uncurry H) :=
    (apply₂ hf measurable_snd ha).mul (apply₂ (gas_meas hv L h l n j) measurable_fst
      (apply₂ hg measurable_snd ha))
  refine Eq.trans (lintegral_lintegral_swap (f:=H) hm.aemeasurable) ?_
  exact lintegral_congr fun P => cross hv hL hh l j (F:=F P) (G:=G P)
    (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)

lemma receipt_eq (hv : Measurable v) (hL : 0 < L) (hh : 0 < h)
    (t R D : ℝ) (O : Fin m → Space) (l j : ℕ) (τ : Perm (Fin (r+p))) :
    receipt (r:=r) (p:=p) v L t h R D O l j τ =
      pay (r:=r) (p:=p) L t R D O τ (wrap L (Half.steps v L h l j)) := by
  refine interchange hv hL hh l j (F:=Harbor.charge L t R D O) (G:=fun P Q => Harbor.ends P Q ∘ τ)
    (charge_meas L t R D O) ?_
  exact measurable_pi_iff.mpr fun i => (measurable_pi_apply (τ i)).comp ends_meas

end Bulk.Anchor
