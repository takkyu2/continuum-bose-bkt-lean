module

public import Bulk.InletPeak

/-! # Cancelling the choice of distinguished label against the factorial -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Estuary
open MeasureTheory Metric Filter Topology
open _root_.Finset hiding dens
open scoped ENNReal Nat
open BoseGas2D.Gas (links pairSum links_permCongr pairSum_comp lintegral_comp_relabel lintegral_sum_type)
open Brook
open Shore (dens dens_meas)
variable {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {F : S → ℝ≥0∞}
    {n j k m i p r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {K H U V : ℝ≥0∞}
open Kernel Limit LoopBounds Half Lagoon
open BoseGas2D.Gas.LoopBounds (blockKernel blockNext)
variable {W : Space → ℝ≥0∞} {v : Space → ℝ≥0∞} {o x y : Space} {L T s t h a b c d ε : ℝ}

lemma focus_sum (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hf : Measurable F) (n : ℕ) :
    sumMass ν M E (n+1) (count F) =
      (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin (n+1)), focus ν M E F 0 π := by
  let G := fun (ι : Type) [Fintype ι] [DecidableEq ι] => focus ν M E F (ι:=ι)
  have hu (x : Fin (n+1)) : ∑ π, G _ x π = ∑ π, G (Fin (n+1)) 0 π := by
    rw [← Equiv.sum_comp (Equiv.swap 0 x).permCongr]
    exact sum_congr rfl fun π _ => by simpa [G] using
      (label (ν:=ν) (M:=M) (E:=E) (F:=F) (Equiv.swap 0 x) 0 π)
  have he (π : Perm (Fin (n+1))) :
      (∫⁻ Y, dens M E π Y * count F Y ∂Measure.pi fun _ => ν) = ∑ x, G _ x π := by
    simp only [count,mul_sum]
    exact lintegral_finsetSum _ fun x _ => Measurable.mul (dens_meas hM hE π)
      (hf.comp (measurable_pi_apply x))
  simp_rw [sumMass,he]
  rw [sum_comm]
  simp_rw [hu]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,Reef.factorial]
  <;> rfl

lemma focus_avg (hv : IsRepulsive v) (hW : Measurable W)
    (L h : ℝ) (m n : ℕ) {D : Leg j → ℝ≥0∞} (hd : Measurable D) :
    avg v L h W m j (n+1) (count D) =
      (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin (n+1)),
        Inlet.peak v L h W m π (fun Y => D (Y 0)) :=
  focus_sum (tilted_meas _ _ hW _) (measurable_legEnergy hv.measurable _ _ _ _) hd n

lemma sum_focus {α : Type} [Fintype α] (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) {F : α → S → ℝ≥0∞} (hf : ∀ a, Measurable (F a))
    (n : ℕ) :
    sumMass ν M E n (count (fun x => ∑ a, F a x)) =
      ∑ a, sumMass ν M E n (count (F a)) := by
  unfold sumMass
  rw [← mul_sum]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  have he (Y : Fin n → S) : count (fun x => ∑ a, F a x) Y = ∑ a, count (F a) Y :=
    sum_comm
  simp_rw [he,mul_sum]
  refine lintegral_finsetSum _ fun a _ => (dens_meas hM hE π).mul ?_
  exact Finset.measurable_sum _ fun i _ => (hf a).comp (measurable_pi_apply i)

end Bulk.Estuary
