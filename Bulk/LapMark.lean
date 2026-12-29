-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified to retain arbitrary functions of a vector winding, 2026.
module

public import BoseGas2D.Gas.LoopChainTools

/-!
# The winding of the loop through one marked point
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal Nat

open BoseGas2D.Gas BoseGas2D.Gas.LoopChain

namespace Bulk.Lap

variable {S : Type*} [MeasurableSpace S] {W : Type*} [AddCommMonoid W] (ν : Measure S) (Mu : W → S → S → ℝ≥0∞)
  (b : W → ℝ≥0∞) (E : S → S → ℝ)

open Classical in
/-- The winding of the loop through the marked point `a`. -/
def vectorSum {ι : Type} [Fintype ι] (a : ι) (π : Equiv.Perm ι) (u : ι → W) : W :=
  ∑ l, if π.SameCycle a l then u l else 0

/-- The links with labels, with the winding test of the marked loop. -/
def weightedLinks {ι : Type} [Fintype ι] (a : ι) (π : Equiv.Perm ι) (w : ι → S) : ℝ≥0∞ :=
  ∑' u : ι → W, (∏ i, Mu (u i) (w i) (w (π i))) * b (vectorSum a π u)

/-- The weight of one permutation with the winding test of the marked loop. -/
def weightedTrace (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι) (π : Equiv.Perm ι) : ℝ≥0∞ :=
  ∫⁻ w : ι → S, weightedLinks Mu b a π w * boltz E w ∂Measure.pi fun _ => ν

def circle (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ w : Fin k → S, (∑' u : Fin k → W, (∏ i, Mu (u i) (w i) (w (finRotate k i))) *
    b (∑ i, u i)) ∂Measure.pi fun _ => ν

variable {ν Mu b E}

theorem measurable_weightedLinks [Countable W] (hM : ∀ u, Measurable (Function.uncurry (Mu u)))
    {ι : Type} [Fintype ι] (a : ι) (π : Equiv.Perm ι) :
    Measurable (weightedLinks Mu b a π : (ι → S) → ℝ≥0∞) := by
  unfold weightedLinks
  refine Measurable.tsum fun u => Measurable.mul_const ?_ _
  exact Finset.measurable_prod _ fun i _ => measurable_link (hM (u i)) i (π i)

theorem vectorSum_relabel {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (a : ι)
    (π : Equiv.Perm ι) (u : ι → W) :
    vectorSum (e a) (e.permCongr π) (fun j => u (e.symm j)) = vectorSum a π u := by
  classical
  unfold vectorSum
  rw [← e.sum_comp]
  simp only [sameCycle_permCongr, Equiv.symm_apply_apply]

omit [MeasurableSpace S] in
theorem weightedLinks_relabel{ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (a : ι)
    (π : Equiv.Perm ι) (w : ι → S) :
    weightedLinks Mu b (e a) (e.permCongr π) (fun j => w (e.symm j)) = weightedLinks Mu b a π w := by
  unfold weightedLinks
  rw [← (Equiv.arrowCongr e (Equiv.refl W)).tsum_eq]
  refine tsum_congr fun u => ?_
  have hu : (Equiv.arrowCongr e (Equiv.refl W)) u = fun j => u (e.symm j) := rfl
  rw [hu, vectorSum_relabel, ← e.prod_comp]
  simp only [permCongr_apply_apply, Equiv.symm_apply_apply]

theorem weightedTrace_relabel [SigmaFinite ν] (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (a : ι) (π : Equiv.Perm ι) :
    weightedTrace ν Mu b E κ (e a) (e.permCongr π) = weightedTrace ν Mu b E ι a π := by
  unfold weightedTrace
  rw [lintegral_relabel (fun _ => ν) e]
  refine lintegral_congr fun w => ?_
  rw [boltz_relabel, weightedLinks_relabel]

theorem vectorSum_sumCongr (k m : ℕ) (σ : Equiv.Perm (Fin m)) (u : Fin (k + 1) ⊕ Fin m → W) :
    vectorSum (Sum.inl 0) (Equiv.sumCongr (finRotate (k + 1)) σ) u =
      ∑ i, u (Sum.inl i) := by
  classical
  unfold vectorSum
  rw [Fintype.sum_sum_type]
  simp only [sameCycle_inl_inl, sameCycle_finRotate, not_sameCycle_inl_inr, ite_true, ite_false,
    Finset.sum_const_zero, add_zero]

omit [MeasurableSpace S] in
/-- The labels of the marked loop and of the other points are summed separately. -/
theorem weightedLinks_sumCongr (k m : ℕ) (σ : Equiv.Perm (Fin m)) (w : Fin (k + 1) ⊕ Fin m → S) :
    weightedLinks Mu b (Sum.inl 0) (Equiv.sumCongr (finRotate (k + 1)) σ) w =
      (∑' u : Fin (k + 1) → W, (∏ i, Mu (u i) (w (Sum.inl i)) (w (Sum.inl (finRotate (k + 1) i)))) *
        b (∑ i, u i)) *
      links (fun x y => ∑' v, Mu v x y) σ fun j => w (Sum.inr j) := by
  rw [links, prod_tsum_fin, ← tsum_sum_mul]
  unfold weightedLinks
  refine tsum_congr fun u => ?_
  rw [vectorSum_sumCongr, Fintype.prod_sum_type]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  ring

/-- Without the interaction of the marked loop, the loop factors out. -/
theorem weightedTrace_le [Countable W] [SigmaFinite ν]
    (hM : ∀ u, Measurable (Function.uncurry (Mu u))) (hE : Measurable (Function.uncurry E))
    (hE0 : ∀ w w', 0 ≤ E w w') (k m : ℕ) (σ : Equiv.Perm (Fin m)) :
    weightedTrace ν Mu b E (Fin (k + 1) ⊕ Fin m) (Sum.inl 0)
        (Equiv.sumCongr (finRotate (k + 1)) σ) ≤
      circle ν Mu b (k + 1) *
        ∫⁻ w, links (fun x y => ∑' v, Mu v x y) σ w * boltz E w ∂(Measure.pi fun _ => ν) := by
  have hM' : Measurable (Function.uncurry fun x y => ∑' v, Mu v x y) :=
    Measurable.tsum hM
  have hf : Measurable fun w : Fin (k + 1) → S => ∑' u : Fin (k + 1) → W,
      (∏ i, Mu (u i) (w i) (w (finRotate (k + 1) i))) *
        b (∑ i, u i) :=
    Measurable.tsum fun u => Measurable.mul_const
      (Finset.measurable_prod _ fun i _ => measurable_link (hM (u i)) i _) _
  have h := lintegral_sum_mul (fun _ : Fin (k + 1) ⊕ Fin m => ν) hf
    ((measurable_links hM' σ).mul (measurable_boltz hE))
  refine le_trans (lintegral_mono fun w => ?_) h.le
  rw [weightedLinks_sumCongr, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (boltz_le_inr hE0 w) _) _

end Bulk.Lap
