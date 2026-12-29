module

public import Bulk.FluxBase

/-! # Keeping the total winding through a two-arm exchange -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Flux
open MeasureTheory RareArms Chessboard Kernel Block Finset
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}

variable {G R : Cover n}

def weight (L : ℝ) (G R : Cover n) (X : Fin n → Space) (π : Perm (Fin n))
    (b a : Lifts n) :=
  ∫⁻ Y, G.1 Y (addLift L (-a) X) * R.1 Y (addLift L b X ∘ π) ∂confM (box L) n

def point (L : ℝ) (H : Cover n) (X : Fin n → Space) (π : Perm (Fin n)) (f : Wind → ℝ≥0∞) :=
  ∑' u : Lifts n, H.1 X (addLift L u (X ∘ π)) * f (∑ i, u i)

lemma reverse (hg : Periodic L G) (hs : star G = G) (X Y : Fin n → Space) (a : Lifts n) :
    G.1 X (addLift L a Y) = G.1 Y (addLift L (-a) X) := by
  have h := hg (-a) X (addLift L a Y)
  have e : addLift L (-a) (addLift L a Y) = Y := by
    funext i
    simp [addLift,add_assoc,← Unfold.period_add,Unfold.period_zero]
  rw [e] at h
  rw [← h,← star_apply G,hs]

lemma fold_point (hL : 0 < L) (hg : Periodic L G) (hs : star G = G) (hr : Periodic L R)
    (X : Fin n → Space) (π : Perm (Fin n)) (f : Wind → ℝ≥0∞) :
    point L (G*R) X π f =
      ∑' b : Lifts n, ∑' a : Lifts n, f ((∑ i, a i) + ∑ i, b i) * weight L G R X π b a := by
  have h := fold_chain (shift_fold hL n) hg.inv hr.inv (Chessboard.mul_apply G R) X (X ∘ π)
    (fun g => f (∑ i, g.toAdd i))
  rw [one_mul] at h
  have hh : point L (G*R) X π f =
      ∫⁻ Y, ∑' k : Lifts n, R.1 Y (addLift L k (X ∘ π)) *
        ∑' a : Lifts n, G.1 X (addLift L a Y) * f (∑ i, (a i + k i)) ∂confM (box L) n := h
  have ha (a k : Lifts n) :
      Measurable fun Y => G.1 X (addLift L a Y) * f (∑ i, (a i + k i)) :=
    (G.measurable_comp measurable_const (addLift_meas L a)).mul_const _
  have hk (k : Lifts n) : Measurable fun Y => R.1 Y (addLift L k (X ∘ π)) :=
    R.measurable_comp measurable_id measurable_const
  have hh' (k : Lifts n) : Measurable fun Y => R.1 Y (addLift L k (X ∘ π)) *
        ∑' a : Lifts n, G.1 X (addLift L a Y) * f (∑ i, (a i + k i)) :=
    (hk k).mul (Measurable.tsum fun a => ha a k)
  rw [hh,lintegral_tsum fun k => (hh' k).aemeasurable,
    ← (Equiv.arrowCongr π.symm (Equiv.refl Wind)).tsum_eq]
  refine tsum_congr fun b => ?_
  let k := b ∘ π
  change (∫⁻ Y, R.1 Y (addLift L k (X ∘ π)) *
      ∑' a : Lifts n, G.1 X (addLift L a Y) * f (∑ i, (a i + k i)) ∂confM (box L) n) = _
  simp_rw [← ENNReal.tsum_mul_left]
  have ht (a : Lifts n) : Measurable fun Y => R.1 Y (addLift L k (X ∘ π)) *
      (G.1 X (addLift L a Y) * f (∑ i, (a i + k i))) := (hk k).mul (ha a k)
  rw [lintegral_tsum fun a => (ht a).aemeasurable]
  refine tsum_congr fun a => ?_
  have he : (∑ i, k i) = ∑ i, b i := Equiv.sum_comp π b
  unfold weight
  have hw : Measurable fun Y => G.1 Y (addLift L (-a) X) * R.1 Y (addLift L b X ∘ π) :=
    (G.measurable_comp measurable_id measurable_const).mul (hk k)
  rw [← lintegral_const_mul _ hw]
  refine lintegral_congr fun Y => ?_
  rw [reverse hg hs,Finset.sum_add_distrib,he]
  change R.1 Y (addLift L b X ∘ π) * _ = _
  ring

lemma fold_one (hL : 0 < L) (hg : Periodic L G) (hs : star G = G) (hr : Periodic L R)
    (X : Fin n → Space) (π : Perm (Fin n)) :
    (∑' b, ∑' a, weight L G R X π b a) = line (wrap L (G*R)) π X := by
  simpa only [point,line,wrap,mul_one,one_mul] using (fold_point hL hg hs hr X π (fun _ => 1)).symm

end Bulk.Half.Flux
