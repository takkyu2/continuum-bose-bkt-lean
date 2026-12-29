module

public import Bulk.ChannelLoopSource

/-! # Closing a chain after disintegration -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.ChannelLoop
open MeasureTheory Finset
open scoped ENNReal Nat
open Chessboard RareArms
open BoseGas2D.Gas (links)
open BoseGas2D.Gas.LoopBounds
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {ν : Measure Space} [SigmaFinite ν] {m n i k r l : ℕ}
    {A : Ker μ} {F : S → S → ℝ≥0∞} {U V : ℝ≥0∞}

namespace Source

variable (D : Source μ ν) {E C : ℝ≥0∞}


def law (n : ℕ) := links D.kernel.1 (finRotate n)

omit [SigmaFinite μ] [SigmaFinite ν] in
lemma law_meas (n : ℕ) : Measurable (D.law n) :=
  BoseGas2D.Gas.measurable_links D.kernel.2 _

lemma trace_eq (m : ℕ) :
    (∫⁻ X, D.law (m+2) X ∂Measure.pi fun _ => μ) =
      trace (Brook.run D.mat (m+2)) := by
  have ht := one_mark D.kernel (0 : Fin (m+2)) (F:=fun _ => 1) measurable_const
  simp only [mul_one,one_mul] at ht
  refine ht.trans ?_
  simp_rw [D.kernel_power]
  have hm : Measurable fun p : S × Space =>
      D.wt p.1 p.2 * (Brook.run D.mat (m+1)).1 p.2 (D.start p.1) :=
    D.weight.mul ((Brook.run D.mat _).measurable_comp measurable_snd (D.point.comp measurable_fst))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have he (z : Space) : Measurable ((Brook.run D.mat (m+1)).1 z) :=
    (Brook.run D.mat _).measurable_comp measurable_const measurable_id
  simp_rw [fun z => D.dis z _ (he z)]
  rw [show Brook.run D.mat (m+2) = Brook.run D.mat (m+1)*Brook.run D.mat 1 from
    Brook.run_add _ (Nat.succ_pos m) one_pos,trace]
  refine lintegral_congr fun z => lintegral_congr fun x => mul_comm ..

lemma mass (hn : n = 2*r) (hr : 0 < r) :
    (∫⁻ X, D.law n X ∂Measure.pi fun _ => μ) = Brook.zed D.mat r := by
  rw [hn,Brook.zed]
  obtain ⟨m,hm⟩ : ∃ m, 2*r = m+2 := ⟨2*r-2,by omega⟩
  rw [hm,D.trace_eq]

end Source

end Bulk.ChannelLoop
