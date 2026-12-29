module

public import Bulk.BeaconInner
public import Bulk.BeaconPairs

/-! # Mass of admitted rows dominates a mean on unmodified paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}
variable {T : ℝ}

open Cut Limit
open scoped Nat

def mean (X : Par) (q : ℝ) (P Q : Arms n j) (B : Place n) :=
  ∑ σ, ENNReal.ofReal (markWeight X.α σ) * paid X q B σ P Q

lemma mean_meas {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → Arms n j} {B : Ω → Place n}
    (hv : Measurable X.v) (q : ℝ) (hp : Measurable P) (hq : Measurable Q) (hb : Measurable B) :
    Measurable fun x => mean X q (P x) (Q x) (B x) :=
  Finset.measurable_fun_sum _ fun σ _ => ((robust_meas hv σ hp hq hb).const_mul _).const_mul _

variable [NeZero X.N] {W : Mix n j}

lemma cut_mean (hv : Measurable X.v)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))
    (h : Good X H j) (hq : 0 ≤ q) (hq' : q ≤ 1) (A B : Place n) :
    armsMean X.v X.L X.h X.m j A B (fun P Q => mean X q P Q B) ≤ cutSum X W A B 1 .count := by
  rw [cut_swap hv hw]
  refine lintegral_mono fun y => ?_
  rw [pathInt_pathInt hv A B y (mean_meas (B:=fun _ => B) hv q
    measurable_fst measurable_snd measurable_const)]
  unfold mean
  rw [lintegral_full_mul hv h.step.le A B y (Ψ:=paid X q B) (fun σ =>
    (robust_meas hv σ measurable_fst measurable_snd (B:=fun _ => B) measurable_const).const_mul _),
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun G _ => ?_
  have hm (S T : Finset (Fin n)) :
      Measurable fun θ => observe X (W G) A B σ G S T 1 .count θ y :=
    obs_meas hv (hw G) (a:=fun _ => A) (e:=fun _ => B) (v:=fun _ => y)
      measurable_const measurable_const measurable_id measurable_const _ _ _ _ _
  dsimp only
  rw [Finset.sum_product]
  simp_rw [← lintegral_finsetSum _ fun T _ => hm _ T]
  rw [← lintegral_finsetSum _ fun S _ => Finset.measurable_fun_sum _ fun T _ => hm S T]
  exact lintegral_mono fun θ => paid_inner h hv hq hq' (hw G) 1

def Yield (X : Par) (n j J : ℕ) (T q : ℝ) (hj : 2*(j+1) ≤ J) :=
  gridMean X.v X.L T X.m (fun w : Legs n J =>
    mean X q (fun i => firstArm hj (w i)) (fun i => secondArm hj (w i))
      fun i => secondAnchor hj (w i))

lemma total_count (hv : IsRepulsive X.v)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))
    (h : Good X H j) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hT : 0 < T) (hj : 2*(j+1) ≤ J) (hh : X.h = 1/T/((J:ℝ)+1)) :
    (n ! : ℝ≥0∞) * gridPart X.v X.L T X.m J n * Yield X n j J T q hj ≤
      ∑ π, total X W T J π .count := by
  have hN : 0 < X.N := NeZero.pos _
  have hL : 0 < X.L := by unfold Par.L; have := h.side;positivity
  have hm : Measurable fun x : Arms n j × Arms n j × Place n => mean X q x.1 x.2.1 x.2.2 :=
    mean_meas hv.measurable q measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)
  rw [sum_count hv.measurable hw,Yield,gridMean_eq_arms hv hL hT X.m n J j hj (mean X q) hm,← hh]
  exact lintegral_mono fun A => lintegral_mono fun B => mul_le_mul_right
    (cut_mean hv.measurable hw h hq hq' A B) _

end Bulk.Turn.Beacon
