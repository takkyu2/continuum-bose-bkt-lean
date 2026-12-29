module

public import Bulk.PorchCalm

/-! # Transferring a physical exponential moment to all sufficiently fine meshes -/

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


def tick (T : ℝ) (j : ℕ) := (1/T)/(j+1)

lemma tick_pos (hT : 0 < T) (j : ℕ) : 0 < tick T j := by unfold tick;positivity

lemma tick_full (T : ℝ) (j : ℕ) : duration (tick T j) j = 1/T := by
  unfold duration tick;push_cast;field_simp

lemma fine (T : ℝ) : ∀ᶠ j in atTop, tick T j ≤ 1/2 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*(1/T)))] with j hj
  rw [tick,div_le_iff₀ (by positivity)]
  linarith

lemma transfer (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (ho : Cane.Separated L R O) (hr : 0 < R) (ha : 0 ≤ α)
    (hb : 0 < b) (ht : k*(1/T)*d ≤ 1) (hδ : 0 < δ) (he : δ ≤ d*b^3)
    (hH : 0 ≤ H)
    (hm : Current.laplace v L T α (Cane.field L R O) n ≤ fac M * Surf.Z v L T n) :
    ∀ᶠ j in atTop, sample hv hL T n j (bad L (tick T j) R b (total δ) H O k) ≤
      4*(fac (-(α*H)+M) * Surf.Z v L T n) := by
  let V := fac M * Surf.Z v L T n
  have hp : 0 < V := pos_iff_ne_zero.mpr (mul_ne_zero (fac_pos _).ne'
    (ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT n)).ne')
  have hv' : V ≠ ∞ := ENNReal.mul_ne_top (fac_fin _) ENNReal.ofReal_ne_top
  have hs : V < 2*V := by
    conv_lhs => rw [← one_mul V]
    rw [ENNReal.mul_lt_mul_iff_left hp.ne' hv'];norm_num
  filter_upwards [fine T,(laplace_lim hv hL hT ho hr ha n).eventually
    (gt_mem_nhds (hm.trans_lt hs))] with j hj h
  have hh := tick_pos hT j
  refine (both hv hL hh hj hb ha (by rw [tick_full];exact ht) hδ he hH T R O n).trans ?_
  refine (mul_le_mul_right (mul_le_mul_right h.le _) _).trans_eq ?_
  rw [← fac_mul,show (4:ℝ≥0∞)=2*2 by norm_num]
  unfold V
  ac_rfl

end Bulk.Porch
