module

public import Bulk.FibreBase

/-! # Exact propagation for one accelerated free particle on the universal cover -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


lemma loose_join (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    loose hv hL ht r n * loose hv hL ht r n =
      loose hv hL (show 0 < 2*t by positivity) r n := by
  refine Ker.ext fun X Y => ?_
  let f (z : Space) := ENNReal.ofReal (Bulk.heat (r*t) (z-X 0)) *
    ENNReal.ofReal (Bulk.heat (r*t) (Y 0-z))
  let G := exactHeat hv hL ht n
  let g (Z : Fin n → Space) := G.1 (drop X) Z * G.1 Z (drop Y)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := (G.measurable_comp measurable_const measurable_id).mul
    (G.measurable_comp measurable_id measurable_const)
  rw [Chessboard.mul_apply]
  refine Eq.trans ?_ ((int_split volume hf hg).trans ?_)
  · exact lintegral_congr fun Z => mul_mul_mul_comm _ _ _ _
  have he : ∫⁻ z, f z = ENNReal.ofReal (Bulk.heat (r*t+r*t) (Y 0-X 0)) :=
    Unfold.lintegral_heat_mul_heat (by positivity) (by positivity) _ _
  have he' : ∫⁻ Z, g Z ∂confM volume n = lifted v L (2*t) (drop X) (drop Y) :=
    (lifted_join hv hL ht _ _).symm
  rw [he,he',show r*t+r*t = r*(2*t) by ring]
  rfl

lemma loose_at (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hr : 0 < r) (n q : ℕ) :
    dyadicPow q (loose hv hL ht r n) =
      loose hv hL (show 0 < 2^q*t by positivity) r n := by
  induction q generalizing t with
  | zero => simp [dyadicPow]
  | succ q ih =>
    rw [dyadicPow,loose_join hv hL ht hr,ih]
    congr 1
    ring

lemma marked_at (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hr : 0 < r)
    (hT : 0 < T) (he : 2^q*t = 1/T) (i : Fin (n+1)) (w : Wind) :
    mass L w (dyadicPow q (widen hv hL ht r i)) =
      mass L w (loose hv hL (one_div_pos.mpr hT) r n) := by
  rw [widen,relabel_pow,mass,relabel_slice,tr_relabel,loose_at hv hL ht hr]
  unfold mass
  congr 3

end Bulk.Half.Fibre
