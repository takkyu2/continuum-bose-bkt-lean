module

public import Bulk.ShoreMark

/-! # Removing a marked cycle under a local tail event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset BoseGas2D.Gas
open BoseGas2D.Gas.Tag (sector relabel card_block)
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {f : S → ℝ} {a b t : ℝ} {B n i k : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open BoseGas2D.Gas.Disk

lemma gate_step [NeZero k] (hf : ∀ x, f x ≤ 1) (B : ℕ) (σ : Perm ι) (u : Fin k → S) (w : ι → S) :
    gate a (total B f (sumCongr (finRotate k) σ) (Sum.elim u w)) ≤ gate (a-k) (total B f σ w) := by
  unfold gate
  split
  · rename_i h
    rw [if_pos (by linarith [total_add hf B σ u w] : a-(k:ℝ) ≤ total B f σ w)]
  · exact zero_le

lemma dens_le (h0 : ∀ w w', 0 ≤ E w w') (hs : ∀ w w', E w w' = E w' w) (σ : Perm ι)
    (u : Fin k → S) (w : ι → S) :
    dens M E (sumCongr (finRotate k) σ) (Sum.elim u w) ≤
    links M (finRotate k) u * dens M E σ w := by
  rw [dens,dens,links_sumCongr,mul_assoc]
  refine mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (neg_le_neg ?_))) _) _
  rw [pairSum_sum_elim hs]
  exact (le_add_of_nonneg_right (pairSum_nonneg h0 _)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h0 _ _))

def bead (ν : Measure S) (M : S → S → ℝ≥0∞) (f : S → ℝ) (i : ℕ) :=
  ∫⁻ u : Fin (i+1) → S, links M (finRotate (i+1)) u * ENNReal.ofReal (f (u 0))
    ∂Measure.pi fun _ => ν

lemma drain (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (h0 : ∀ w w', 0 ≤ E w w') (hs : ∀ w w', E w w' = E w' w)
    (hf : Measurable f) (hf₁ : ∀ x, f x ≤ 1) (i : ℕ) (σ : Perm ι) :
    mark ν M E B f a (Sum.inl 0) (sumCongr (finRotate (i+1)) σ) ≤
      if i < B then bead ν M f i * mass ν M E B f (a-((i+1:ℕ):ℝ)) σ else 0 := by
  by_cases hi : i < B
  · rw [if_pos hi]
    let π := sumCongr (finRotate (i+1)) σ
    have hm := ((dens_meas hM hE π).mul ((gate_meas a).comp (total_meas hf B π))).mul
      (score_meas hf B π (Sum.inl 0)).ennreal_ofReal
    have hn := (dens_meas hM hE σ).mul ((gate_meas (a-((i+1:ℕ):ℝ))).comp (total_meas hf B σ))
    have hb := (measurable_links hM (finRotate (i+1))).mul (hf.comp (measurable_pi_apply 0)).ennreal_ofReal
    erw [mark,lintegral_sum_type hm,mass,← lintegral_const_mul _ hn]
    refine lintegral_mono fun w => ?_
    erw [bead,← lintegral_mul_const _ hb]
    refine lintegral_mono fun u => ?_
    simp only [π,Pi.mul_apply,Function.comp_apply,score,card_block,
      show i+1 ≤ B from hi,↓reduceIte,Sum.elim_inl]
    refine (mul_le_mul_left (mul_le_mul' (dens_le h0 hs σ u w) (gate_step hf₁ B σ u w)) _).trans_eq ?_
    ring
  · simp [hi,mark,score,card_block,show ¬i+1 ≤ B by omega]

end Bulk.Shore
