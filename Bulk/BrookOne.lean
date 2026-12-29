module

public import Bulk.BrookPower
public import BoseGas2D.Gas.LoopGasSplit

/-! # The single-position marginal for an arbitrary measurable nonnegative kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.LoopBounds

lemma steps_end (A : Ker μ) (j : ℕ) (x y : Space) :
    steps μ (fun _ => A.1) j (fun z => A.1 z y) x = (run A (j+1)).1 x y := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [steps,step]
    simp_rw [ih]
    rfl

lemma steps_F (A : Ker μ) (j : ℕ) {F : Space → ℝ≥0∞} (hF : Measurable F) (x : Space) :
    steps μ (fun _ => A.1) j (step μ A.1 F) x =
      ∫⁻ y, (run A (j+1)).1 x y * F y ∂μ := by
  let B : Ker μ := ⟨fun x _ => F x,hF.comp measurable_fst⟩
  change _ = (run A (j+1)*B).1 x x
  suffices ∀ z, steps μ (fun _ => A.1) j (step μ A.1 F) z =
      (pw A j * B).1 z x from this x
  induction j with
  | zero => intro z; rfl
  | succ j ih =>
    intro z
    rw [pw,mul_assoc,steps,step,Chessboard.mul_apply]
    exact lintegral_congr fun y => congrArg _ (ih y)

lemma one_mark (A : Ker μ) (i : Fin (n+1)) {F : Space → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w, links A.1 (finRotate (n+1)) w * F (w i) ∂Measure.pi fun _ => μ) =
      ∫⁻ x, F x * (run A (n+1)).1 x x ∂μ := by
  have hr := lintegral_links_rotate (ν:=μ) A.1 i (fun w => F (w 0))
  simp only [zero_add] at hr
  refine hr.trans ?_
  simp_rw [mul_comm (links _ _ _)]
  have h := lintegral_loop (ν:=μ) (M:=fun _ _ => A.1)
    (fun _ => A.measurable_comp (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)) hf n
  simp_rw [steps_end] at h
  exact h

end Bulk.Brook
