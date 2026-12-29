module

public import Bulk.CabinOne

/-! # Exterior cost of an entire string -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)


def outside (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (E : Paths m j) (P : Paths n j) :=
  ∑ i, ∑ w, legEnergy v L h l (P i) (E w)

lemma outside_nn (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (l : ℕ) (E : Paths m j) (P : Paths n j) :
    0 ≤ outside v L h l E P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => legEnergy_nonneg _ _ hh.le _ _ _

lemma outside_meas {Ω : Type} [MeasurableSpace Ω] {e : Ω → Paths m j} {p : Ω → Paths n j}
    (hv : Measurable v) (he : Measurable e) (hp : Measurable p) (L h : ℝ) (l : ℕ) :
    Measurable fun z => outside v L h l (e z) (p z) := by
  unfold outside
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun w _ =>
    Anchor.apply₂ (measurable_legEnergy hv L h l j) ((measurable_pi_apply i).comp hp)
      ((measurable_pi_apply w).comp he)

lemma exterior (hv : Measurable v) (g : Guard v C R) (hL : 0 < L) (hr : R ≤ r)
    (hh : 0 < h) (hb : 0 ≤ B) (hy : torusNorm L (y-x) ≤ r) (l : ℕ)
    {μ : Measure (Paths n j)} (hp : ∀ᵐ P ∂μ, Inside L r x P)
    (hf : Smooth L h B x y μ) (E : Paths m j) :
    (∫⁻ P, ENNReal.ofReal (outside v L h l E P) ∂μ) ≤
      ENNReal.ofReal (C*B * (hazard L h r n x E+hazard L h r n y E)) := by
  let F (i : Fin n) (w : Fin m) (P : Paths n j) := legEnergy v L h l (P i) (E w)
  let A (i : Fin n) (w : Fin m) := C*B * (h * visit L h r x i (E w) + h * visit L h r y i (E w))
  have hm (i w) : Measurable (F i w) := by
    unfold F; exact Anchor.apply₂ (measurable_legEnergy hv L h l j) (by fun_prop) measurable_const
  have hn (i w P) : 0 ≤ F i w P := legEnergy_nonneg _ _ hh.le _ _ _
  have ha (i w) : 0 ≤ A i w := mul_nonneg (mul_nonneg g.pos.le hb) (add_nonneg
    (mul_nonneg hh.le (visit_nn _ _ _ _ _ _)) (mul_nonneg hh.le (visit_nn _ _ _ _ _ _)))
  have he := summed (μ:=μ) (fun i P => ∑ w, F i w P)
    (fun i => Finset.measurable_sum _ fun w _ => hm i w)
    (fun i P => sum_nonneg fun w _ => hn i w P) (fun i => ∑ w, A i w)
    (fun i => sum_nonneg fun w _ => ha i w) fun i =>
      summed (F i) (hm i) (hn i) (A i) (ha i)
        (fun w => one_cost hv g hL hr hh hb hy l hp hf i (E w))
  refine he.trans (le_of_eq ?_)
  simp only [A,← Finset.mul_sum,Finset.sum_add_distrib,hazard]

end Bulk.Cabin
