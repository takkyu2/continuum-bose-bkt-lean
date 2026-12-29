module

public import Bulk.ChannelLoopCut

/-! # Adjacent and separated pairs of marked blocks -/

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


def pair (a b : Fin (n+1)) (F : S → S → ℝ≥0∞) :=
  ∫⁻ X, D.law (n+1) X * F (X a) (X b) ∂Measure.pi fun _ => μ

omit [SigmaFinite ν] in
lemma turn (a b : Fin (n+1)) (F : S → S → ℝ≥0∞) :
    D.pair a b F = D.pair 0 (b-a) F := by
  have ht := lintegral_links_rotate (ν:=μ) D.kernel.1 a (fun X => F (X 0) (X (b-a)))
  simp only [zero_add,sub_add_cancel] at ht
  exact ht

lemma next (h : Mooring.Control D.mat C E) (hr : 6 ≤ r) (hn : n+1 = 2*r)
    {a b : Fin (n+1)} (he : b-a = 1) (hf : Measurable (Function.uncurry F)) :
    D.pair a b F ≤ (∫⁻ X, ∫⁻ Y, D.wt X (D.start Y) * D.weightSum Y * F X Y ∂μ ∂μ) *
      (E*C^11*Brook.zed D.mat r) := by
  have hm : Measurable fun p : S × S => D.wt p.1 (D.start p.2) * D.weightSum p.2 * F p.1 p.2 :=
    (D.kernel.2.mul (D.weightSum_meas.comp measurable_snd)).mul hf
  have h₀ : (1 : Fin (n+1)) = ⟨0+1,by omega⟩ := by
    apply Fin.ext;simp;omega
  rw [D.turn,he,h₀,pair,law,two_marks D.kernel (by omega : 0 < n) F hf]
  erw [← lintegral_mul_const _ hm.lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  erw [← lintegral_mul_const _ (hm.comp (measurable_const.prodMk measurable_id))]
  refine lintegral_mono fun y => ?_
  have hh := D.one h hr (show 2 ≤ n-(0+1)+1 by omega) (by omega) (by omega) y x
  refine (mul_le_mul_right (mul_le_mul_right hh _) _).trans_eq ?_
  simp only [Function.comp_apply,id_eq,D.kernel_one];ring

lemma gap (h : Mooring.Control D.mat C E) (hr : 6 ≤ r) (hn : n+1 = 2*r)
    {a b : Fin (n+1)} (ha : 2 ≤ (b-a).val) (hb : (b-a).val < n)
    (hf : Measurable (Function.uncurry F)) :
    D.pair a b F ≤ (∫⁻ X, ∫⁻ Y, D.weightSum X * D.weightSum Y * F X Y ∂μ ∂μ) *
      (E^2*C^11*Brook.zed D.mat r) := by
  have hm : Measurable fun p : S × S => D.weightSum p.1 * D.weightSum p.2 * F p.1 p.2 :=
    ((D.weightSum_meas.comp measurable_fst).mul (D.weightSum_meas.comp measurable_snd)).mul hf
  obtain ⟨m,he⟩ : ∃ m, (b-a).val = m+1 := ⟨(b-a).val-1,by omega⟩
  have h₀ : b-a = ⟨m+1,by omega⟩ := Fin.ext he
  rw [D.turn,h₀,pair,law,two_marks D.kernel (by omega : m < n) F hf]
  erw [← lintegral_mul_const _ hm.lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  erw [← lintegral_mul_const _ (hm.comp (measurable_const.prodMk measurable_id))]
  refine lintegral_mono fun y => ?_
  have hh := D.two h hr (show 2 ≤ m+1 by omega) (show 2 ≤ n-(m+1)+1 by omega) (by omega) x y
  rw [mul_left_comm]
  refine le_trans ?_ (le_trans (mul_le_mul_right hh (F x y)) (le_of_eq ?_))
  · exact le_rfl
  simp only [Function.comp_apply,id_eq];ring

end Source

end Bulk.ChannelLoop
