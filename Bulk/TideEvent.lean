module

public import Bulk.FenPhysical
public import Bulk.ShorePhysical
public import Bulk.DunePhysical

/-! # A position and permutation event at the physical time origin -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tide
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal Fen
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}
    {f : Space → ℝ} {π : Perm (Fin n)} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

def trace (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (F : Perm (Fin n) → Vec Space n → ℝ≥0∞) :=
  mean L fun P : Vec Space n => ∑ π : Perm (Fin n),
    F π P * (Half.heat hv hL (one_div_pos.mpr hT) n).1 P (P ∘ π)

def short (B : ℕ) (f : Space → ℝ) (a : ℝ) (π : Perm (Fin n)) (P : Vec Space n) : ℝ≥0∞ :=
  if a ≤ Shore.total B f π P then 1 else 0

lemma short_meas (hf : Measurable f) (B : ℕ) (a : ℝ) (π : Perm (Fin n)) :
    Measurable (short B f a π) :=
  Measurable.ite (measurableSet_le measurable_const (Shore.total_meas hf B π))
    measurable_const measurable_const

lemma short_one (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hf : Measurable f) (B : ℕ) (a : ℝ) (π : Perm (Fin n)) :
    (∫⁻ P, short B f a π P * (Half.heat hv hL (one_div_pos.mpr hT) n).1 P (P ∘ π)
      ∂Measure.pi fun _ => box L) =
      ENNReal.ofReal (Tag.weight L (Shore.mask B f a π (planeKernel v L (1/T))) π) := by
  have := isFiniteMeasure_cellVol hL n
  have ht := one_div_pos.mpr hT
  have hp := Shore.dominated (a:=a) (B:=B) hf π
    (isDominated_planeKernel hv.measurable L ht)
  have hu := (isFrame_closed hL n π).tsum_lintegral hp hL ht isWeight_one fun _ => zero_le_one
  simp only [one_mul, ENNReal.ofReal_one, mul_one] at hu
  change (∫⁻ P, short B f a π P * (Half.heat hv hL ht n).1 P (P ∘ π) ∂Slab.cellConf L n) = _
  rw [← Slab.cellVol_eq,Tag.weight,← hu]
  simp_rw [heat_sum,← ENNReal.tsum_mul_left]
  rw [← lintegral_tsum (fun u => ((isFrame_closed hL n π).measurable_kernel hp L u).ennreal_ofReal.aemeasurable)]
  refine lintegral_congr fun P => tsum_congr fun u => ?_
  by_cases he : a ≤ Shore.total B f π P
  · simp [short,Shore.mask,he,lifted]
  simp [short,Shore.mask,he]

lemma short_total (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hf : Measurable f) (B : ℕ) (a : ℝ) (n : ℕ) :
    trace hv hL hT (short (n:=n) B f a) = ENNReal.ofReal (Shore.num v L T B f n a) := by
  have ht := one_div_pos.mpr hT
  have hm (π : Perm (Fin n)) : Measurable (fun P =>
      short B f a π P * (Half.heat hv hL ht n).1 P (P ∘ π)) :=
    (short_meas hf B a π).mul ((Half.heat hv hL ht n).measurable_comp measurable_id (by fun_prop))
  rw [trace,mean,lintegral_finsetSum _ (fun i _ => hm i),Shore.num,Shore.event,
    ← inv_factorial_mul_ofReal,ENNReal.ofReal_sum_of_nonneg (fun π _ =>
      Tag.weight_nonneg (Shore.dominated hf π (isDominated_planeKernel hv.measurable L ht)) π)]
  simp_rw [short_one hv hL hT hf]

end Bulk.Tide
