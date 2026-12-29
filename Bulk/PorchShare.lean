module

public import Bulk.PorchBlend

/-! # An exponential tail comparison for a weighted population -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Porch
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
open BoseGas2D.Gas (pairSum pairSum_comp links lintegral_comp_relabel)
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi blockKernel blockNext)
open Harbor
open Cove Quay Basin


def share [Fintype ι] (w : ι → ℝ) (α H : ℝ) (i : ι) :=
  ENNReal.ofReal (w i / (∑ i, w i)) * fac (-(α*H))

lemma shares [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (α H : ℝ) :
    ∑ i, share w α H i ≤ fac (-(α*H)) := by
  have hn := sum_nonneg (s:=univ) (fun i _ => hw i)
  unfold share
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hw i) hn),
    ← Finset.sum_div]
  refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr ?_)
  by_cases he : (∑ i, w i) = 0
  · simp [he]
  rw [div_self he]

lemma above [Fintype ι] {w f : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ α)
    (hh : (∑ i, w i) * H < ∑ i, w i * f i) :
    1 ≤ ∑ i, share w α H i * fac (α*f i) := by
  have h₀ : 0 < ∑ i, w i := by
    by_contra! he
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp
      (le_antisymm he (sum_nonneg (fun i _ => hw i)))
    simp [fun i => hz i (mem_univ i)] at hh
  have ht (i) : w i * (1 + α*(f i-H)) ≤ w i * Real.exp (-(α*H)+α*f i) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(α*H)+α*f i)]) (hw i)
  have he : (∑ i, w i * (1 + α*(f i-H))) =
      (∑ i, w i) + α*((∑ i, w i * f i) - (∑ i, w i)*H) := by
    rw [Finset.sum_mul,← sum_sub_distrib,Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [share,mul_assoc,fac_mul]
  simp only [fac,
    ← ENNReal.ofReal_mul (div_nonneg (hw _) h₀.le),div_mul_eq_mul_div]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg
    (mul_nonneg (hw i) (Real.exp_pos _).le) h₀.le),← Finset.sum_div,
    ENNReal.one_le_ofReal,le_div_iff₀ h₀,one_mul]
  refine le_trans ?_ (sum_le_sum (s:=univ) fun i _ => ht i)
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr hh.le))

end Bulk.Porch
