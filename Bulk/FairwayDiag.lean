module

public import Bulk.FairwayIntegral

/-! # Bounding the two projections of a single opening -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fairway
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

variable {W : Paths (k+1) j → Space → ℝ≥0∞} {D : Paths (1+p) j}
open Anchor (apply₂)

open Inward (duration)
open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open Inlet Cut Unfold

structure Budget (L : ℝ) (K : Space → Space → ℝ≥0∞) (U : ℝ≥0∞) : Prop where
  row : ∀ x, (∫⁻ y, K x y ∂box L) ≤ U
  col : ∀ y, (∫⁻ x, K x y ∂box L) ≤ U

lemma single_point {f : Space → ℝ≥0∞} (hf : Measurable f) (L : ℝ) :
    (∫⁻ P : Vec Space 1, f (P 0) ∂Measure.pi fun _ => box L) = ∫⁻ x, f x ∂box L :=
  (measurePreserving_funUnique (box L) (Fin 1)).lintegral_comp hf

def splice (P : Vec Space 1) (A : Vec Space p) : Vec Space (1+p) :=
  Sum.elim P A ∘ finSumFinEquiv.symm

lemma splice_meas (A : Vec Space p) : Measurable fun P => splice P A := by
  refine Measurable.of_eval fun i => ?_
  simp only [splice,Function.comp_apply]
  cases finSumFinEquiv.symm i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop

lemma splice_eq (P Q : Vec Space 1) (A : Vec Space p) :
    Harbor.ends P (splice Q A) = splice P A := by
  funext i
  simp only [Harbor.ends,splice,Function.comp_apply,Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i <;> rfl

lemma splice_left (P : Vec Space 1) (A : Vec Space p) : splice P A (Keel.left 1 p 0) = P 0 := by
  simp [splice,Keel.left]

lemma two_proj (hK : Measurable (Function.uncurry D₀)) (hb : Budget L D₀ U)
    {f : Vec Space 1 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Q : Vec Space 1, ∫⁻ P : Vec Space 1, D₀ (P 0) (Q 0) * (f Q + f P)
        ∂Measure.pi (fun _ => box L) ∂Measure.pi fun _ => box L) ≤
    2 * U * ∫⁻ P, f P ∂Measure.pi fun _ => box L := by
  let ν : Measure (Vec Space 1) := Measure.pi fun _ => box L
  let F (Q P : Vec Space 1) := D₀ (P 0) (Q 0) * f Q
  let G (Q P : Vec Space 1) := D₀ (P 0) (Q 0) * f P
  have hm (Q : Vec Space 1) : Measurable fun P : Vec Space 1 => D₀ (P 0) (Q 0) :=
    apply₂ hK (measurable_pi_apply _) measurable_const
  have hF : Measurable (Function.uncurry F) :=
    (apply₂ hK (by fun_prop) (by fun_prop)).mul (hf.comp measurable_fst)
  have hG : Measurable (Function.uncurry G) :=
    (apply₂ hK (by fun_prop) (by fun_prop)).mul (hf.comp measurable_snd)
  simp_rw [mul_add]
  change (∫⁻ Q, ∫⁻ P, F Q P + G Q P ∂ν ∂ν) ≤ _
  have he (Q) : (∫⁻ P, F Q P + G Q P ∂ν) =
      (∫⁻ P, F Q P ∂ν) + (∫⁻ P, G Q P ∂ν) :=
    lintegral_add_left ((hm Q).mul measurable_const) _
  simp_rw [he]
  have hFm : Measurable fun Q => ∫⁻ P, F Q P ∂ν := hF.lintegral_prod_right'
  rw [lintegral_add_left hFm,lintegral_lintegral_swap (f:=G)
    hG.aemeasurable,two_mul,add_mul,← lintegral_const_mul _ hf]
  refine add_le_add (lintegral_mono fun Q => ?_) (lintegral_mono fun P => ?_)
  · unfold F ν
    rw [lintegral_mul_const _ (hm Q),
      single_point (f:=fun x => D₀ x (Q 0)) (apply₂ hK measurable_id measurable_const)]
    exact mul_le_mul_left (hb.col (Q 0)) _
  · unfold G ν
    have hx : Measurable fun Q : Vec Space 1 => D₀ (P 0) (Q 0) :=
      apply₂ hK measurable_const (measurable_pi_apply _)
    rw [lintegral_mul_const _ hx,
      single_point (f:=D₀ (P 0)) (apply₂ hK measurable_const measurable_id)]
    exact mul_le_mul_left (hb.row (P 0)) _

lemma diag_bound (hK : Measurable (Function.uncurry D₀)) (hb : Budget L D₀ U)
    {J : Vec Space (1+p) → ℝ≥0∞} (hJ : Measurable J) :
    (∫⁻ P : Vec Space 1, ∫⁻ Q, bind D₀ P Q * (J Q + J (Harbor.ends P Q))
      ∂Measure.pi (fun _ => box L) ∂Measure.pi fun _ => box L) ≤
      2 * U * ∫⁻ Q, J Q ∂Measure.pi fun _ => box L := by
  let F (P : Vec Space 1) (Q : Vec Space (1+p)) := bind D₀ P Q * (J Q + J (Harbor.ends P Q))
  have hm : Measurable (Function.uncurry F) :=
    (bind_meas hK _).mul ((hJ.comp measurable_snd).add (hJ.comp Anchor.ends_meas))
  have ht : Measurable fun Q => ∫⁻ P, F P Q ∂Measure.pi fun _ => box L :=
    (show Measurable fun z : Vec Space (1+p) × Vec Space 1 => F z.2 z.1 from
      hm.comp measurable_swap).lintegral_prod_right'
  rw [lintegral_lintegral_swap (f:=F) hm.aemeasurable,← lintegral_const_mul _ hJ,
    Keel.decompose finSumFinEquiv ht,Keel.decompose finSumFinEquiv (show Measurable fun Q => 2*U*J Q from measurable_const.mul hJ)]
  refine lintegral_mono fun A => ?_
  change (∫⁻ Q : Vec Space 1, ∫⁻ P, F P (splice Q A)
    ∂Measure.pi (fun _ => box L) ∂Measure.pi fun _ => box L) ≤
    ∫⁻ Q, 2 * U * J (splice Q A) ∂Measure.pi fun _ => box L
  simp only [F,bind,splice_left,splice_eq]
  rw [lintegral_const_mul _ (show Measurable fun P => J (splice P A) from hJ.comp (splice_meas A))]
  exact two_proj hK hb (hJ.comp (splice_meas A))

end Bulk.Fairway
