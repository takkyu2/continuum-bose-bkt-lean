module

public import Bulk.EstuaryGrid
public import Bulk.EstuaryCompare

/-! # Embedding the confined law in the full periodic integral -/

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

def chamber (o : Space) (s : ℝ) (j k : ℕ) : Set (Fin k → Leg j) :=
  Set.univ.pi fun _ => Set.univ.pi fun _ => ball o (radius s)

lemma chamber_meas (o : Space) (s : ℝ) (j k : ℕ) : MeasurableSet (chamber o s j k) :=
  MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_ball

lemma chamber_law (hc : ball o (radius s) ⊆ cell L) (j k : ℕ) :
    law o s j k =
      (Measure.pi fun _ : Fin k => cellLegs L j).restrict (chamber o s j k) := by
  have he : (volume.restrict (cell L)).restrict (ball o (radius s)) = room s o := by
    rw [Measure.restrict_restrict measurableSet_ball,Set.inter_eq_left.mpr hc]; rfl
  simp only [chamber,cellLegs,Measure.restrict_pi_pi,he,law,legs]

lemma links_lower (hw : ∀ x, 1 ≤ ENNReal.ofReal (Real.exp a)*W x)
    (L h : ℝ) (X : Fin k → Leg j) :
    loop h j k X ≤ ENNReal.ofReal (Real.exp (k*a)) * links (tilted L h W j) (finRotate k) X := by
  rw [Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_pos _).le,links,
    ← show ∏ _ : Fin k, ENNReal.ofReal (Real.exp a) = ENNReal.ofReal (Real.exp a)^k by simp,
    ← prod_mul_distrib]
  unfold loop links
  refine prod_le_prod' fun i _ => ?_
  rw [tilted,← mul_assoc]
  refine le_trans (le_of_eq (one_mul _).symm) (mul_le_mul' (hw _) ?_)
  unfold blockKernel
  exact prod_le_prod' fun l _ => walk_le L h _ _

lemma contribute [NeZero k] (hc : ball o (radius s) ⊆ cell L)
    (hw : ∀ x, 1 ≤ ENNReal.ofReal (Real.exp a)*W x)
    (h : ℝ) (m : ℕ) (Y : Fin n → Leg j) :
    (∫⁻ X, loop h j k X * extra (legEnergy v L h m) Y X ∂law o s j k) ≤
      ENNReal.ofReal (Real.exp (k*a)) * contribution (cellLegs L j) (tilted L h W j)
        (legEnergy v L h m) (pin L (radius s) o) k Y := by
  rw [chamber_law hc,contribution,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (chamber o s j k) _)
  refine setLIntegral_mono' (chamber_meas o s j k) fun X hx => ?_
  have hm (a : Fin k) (i : Fin (j+1)) := hx a (Set.mem_univ _) i (Set.mem_univ _)
  have he : pin L (radius s) o (X 0) = 1 := by
    simpa using pins hm (NeZero.pos k) L
  rw [he,mul_one,← mul_assoc]
  exact mul_le_mul_left (links_lower hw L h X) _

end Bulk.Estuary
