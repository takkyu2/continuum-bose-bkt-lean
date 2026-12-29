module

public import Bulk.AnchorStow

/-! # Both endpoint projections of the broadened string heat weight -/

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

lemma diag_integral (hL : 0 < L) (ht : 0 < t)
    (R D : ℝ) (O : Fin m → Space) {J : Vec Space (r+p) → ℝ≥0∞} (hJ : Measurable J) :
    (∫⁻ P : Vec Space r, ∫⁻ Q, Harbor.charge L t R D O P Q * (J Q + J (Harbor.ends P Q))
      ∂Measure.pi (fun _ => box L) ∂Measure.pi fun _ => box L) =
      ENNReal.ofReal (Canal.rate D)^r * Keel.both L (2*t) (Mast.Far L R 0 O) r p J := by
  let M := Keel.test (Mast.Far L R 0 O)
  let f := Keel.pairWeight L (2*t) M (fromZero 1) J
  let g := Keel.pairWeight L (2*t) M (toLast 1) J
  have hM : Measurable (Function.uncurry M) := (Mast.far_meas _ _ _ _).test_meas
  have hf : Measurable f := Keel.pair_meas hM hJ _ _ _
  have hg : Measurable g := Keel.pair_meas hM hJ _ _ _
  have he : (∫⁻ Y, (f Y + g Y) ∂Measure.pi fun _ => box L) =
      Keel.both L (2*t) (Mast.Far L R 0 O) r p J := by
    rw [lintegral_add_left hf,Keel.both]
    have hu := Keel.push hL (show 0 < 2*t by positivity) hM hJ 0
    have hv := Keel.push_flip hL (show 0 < 2*t by positivity) hM hJ 0
    simp only [zero_add,Nat.cast_one,one_mul] at hu hv
    exact congrArg₂ (· + ·) hu hv
  have hw : Measurable (fun Y => ENNReal.ofReal (Canal.rate D) ^ r * (f Y + g Y)) :=
    measurable_const.mul (hf.add hg)
  rw [← he,← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    Keel.decompose (orient r p) hw]
  refine lintegral_congr fun P => lintegral_congr fun Q => ?_
  change Harbor.charge L t R D O P Q * _ = _ * (f (stow P Q) + g (stow P Q))
  simp only [stow_cost,f,g,Keel.pairWeight,stow_Q,stow_P,M,mul_assoc,mul_add]

end Bulk.Anchor
