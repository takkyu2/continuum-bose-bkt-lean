module

public import Bulk.CountedQuadratic
public import Bulk.WalkLimit

/-! # Averaging the square root before removing the time mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Counted
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Tally
open BoseGas2D.Gas (orbit)
variable {x₀ y₀ U₀ w₀ : ℝ}


lemma amount [Nonempty (Fin n)] (ha : 0 < α) (ha' : α ≤ 1) (hz : 0 < w₀)
    (hx : w₀*α*n ≤ x₀) (hn : 2 ≤ w₀^2*n*α) (π : Perm (Fin n)) :
    (∑ W, ENNReal.ofReal (markWeight α W) * ENNReal.ofReal (score W π)) ≤
      ENNReal.ofReal x₀ + (ENNReal.ofReal (α/w₀) * ENNReal.ofReal n) * giant (w₀^2/2*n) π := by
  have hw := Sail.law (ι:=Fin n) ha.le ha'
  have hn' : 0 < n := Fin.pos_iff_nonempty.mpr inferInstance
  simp only [← ENNReal.ofReal_mul (hw.nn _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun W _ => mul_nonneg (hw.nn _) (score_nn ..)),
    mul_assoc,giant,← ENNReal.ofReal_mul (by positivity),mul_div_cancel₀ _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal (expected ha ha' hz hx hn π)).trans ENNReal.ofReal_add_le

lemma score_le [Nonempty (Fin n)] (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ)
    (ha : 0 < α) (ha' : α ≤ 1) (hz : 0 < w₀)
    (hx : w₀*α*n ≤ x₀) (hn : 2 ≤ w₀^2*n*α) (j : ℕ) :
    mean hv hL T α (n:=n) (j:=j) (fun W π _ => ENNReal.ofReal (score W π)) ≤
      ENNReal.ofReal x₀ * sample hv hL T n j (fun _ _ => 1) +
      (ENNReal.ofReal (α/w₀)*ENNReal.ofReal n) *
        sample hv hL T n j (fun π _ => giant (w₀^2/2*n) π) := by
  let F : Walk.Test n j := fun _ _ _ => ENNReal.ofReal x₀ * 1
  let G : Walk.Test n j := fun _ π _ =>
    (ENNReal.ofReal (α/w₀)*ENNReal.ofReal n) * giant (w₀^2/2*n) π
  refine le_trans (b:=mean hv hL T α (fun W π P => F W π P + G W π P)) ?_ ?_
  · unfold F G
    rw [Walk.marks hv hL T α (fun _ _ => measurable_const),Walk.constant hv hL T ha.le ha']
    exact sample_le hv hL T n j (fun π _ => by simpa using amount ha ha' hz hx hn π)
  rw [plus hv hL T α (F:=F) (R:=G) (fun _ _ => measurable_const) (fun _ _ => measurable_const)]
  unfold F G
  rw [Walk.constant hv hL T ha.le ha',Walk.constant hv hL T ha.le ha',
    Walk.scale hv hL T n j _ (F:=fun _ _ => 1) (fun _ => measurable_const),
    Walk.scale hv hL T n j _ (F:=fun π _ => giant (w₀^2/2*n) π) (fun _ => measurable_const)]

end Bulk.Counted
