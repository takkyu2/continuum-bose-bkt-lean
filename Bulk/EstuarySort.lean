module

public import Bulk.BrookInsert
public import Bulk.ShoreSort

/-! # Sorting a local particle count according to its permutation cycle -/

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

def sumMass (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ)
    (n : ℕ) (D : (Fin n → S) → ℝ≥0∞) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), ∫⁻ Y, dens M E π Y * D Y ∂Measure.pi fun _ => ν

def count (F : S → ℝ≥0∞) (Y : ι → S) := ∑ i, F (Y i)

def focus (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ) (F : S → ℝ≥0∞)
    (x : ι) (π : Perm ι) :=
  ∫⁻ Y, dens M E π Y * F (Y x) ∂Measure.pi fun _ => ν

lemma label (e : ι ≃ κ) (x : ι) (π : Perm ι) :
    focus ν M E F (e x) (e.permCongr π) = focus ν M E F x π := by
  rw [focus,focus,← lintegral_comp_relabel e]
  refine lintegral_congr fun Y => ?_
  rw [dens,dens,links_permCongr,pairSum_comp]
  rfl

lemma by_cycle (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hf : Measurable F) (n : ℕ) :
    sumMass ν M E (n+1) (count F) = ∑ i ∈ range (n+1), ((n-i)! : ℝ≥0∞)⁻¹ *
      ∑ σ : Perm (Fin (n-i)), focus ν M E F (Sum.inl 0) (sumCongr (finRotate (i+1)) σ) := by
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
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
  exact BoseGas2D.Gas.Tag.sort G (fun _ _ _ _ _ _ e x π => label e x π) n

end Bulk.Estuary
