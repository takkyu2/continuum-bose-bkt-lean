module

public import Bulk.AnchorPay

/-! # Passing to the heat kernel at a fixed number of marked strings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Anchor
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold
open Harbor Filter Topology

lemma twice_dct {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {f : ℕ → A → B → ℝ≥0∞} {g : A → B → ℝ≥0∞}
    (hm : ∀ j, Measurable (Function.uncurry (f j))) (hu : ∀ j a b, f j a b ≤ V) (hf : V ≠ ∞)
    (hc : ∀ a b, Tendsto (fun j => f j a b) atTop (𝓝 (g a b))) :
    Tendsto (fun j => ∫⁻ a, ∫⁻ b, f j a b ∂μ ∂ν) atTop (𝓝 (∫⁻ a, ∫⁻ b, g a b ∂μ ∂ν)) := by
  refine tendsto_lintegral_of_dominated_convergence (fun _ => V*μ Set.univ)
    (fun j => (hm j).lintegral_prod_right')
    (fun j => .of_forall fun P => (lintegral_mono (hu j P)).trans_eq (lintegral_const _))
    (by rw [lintegral_const];exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hf (measure_ne_top _ _)) (measure_ne_top _ _))
    (.of_forall fun P => ?_)
  refine tendsto_lintegral_of_dominated_convergence (fun _ => V)
    (fun j => apply₂ (hm j) (measurable_const (a:=P)) measurable_id) (fun j => .of_forall (hu j P))
    (by rw [lintegral_const];exact ENNReal.mul_ne_top hf (measure_ne_top _ _))
    (.of_forall fun Q => ?_)
  exact hc P Q

lemma pay_lim (hL : 0 < L) (ht : 0 < t)
    (R D : ℝ) (O : Fin m → Space) (τ : Perm (Fin (r+p)))
    {A : ℕ → Inlet.Map (r+p)} {B : Inlet.Map (r+p)}
    (hA : ∀ j, Measurable (Function.uncurry (A j)))
    (hu : ∀ j P Q, A j P Q ≤ V) (hv : V ≠ ∞)
    (hc : ∀ P Q, Tendsto (fun j => A j P Q) atTop (𝓝 (B P Q))) :
    Tendsto (fun j => pay (r:=r) (p:=p) L t R D O τ (A j))
      atTop (𝓝 (pay (r:=r) (p:=p) L t R D O τ B)) := by
  let μ : Measure (Vec Space (r+p)) := Measure.pi fun _ => box L
  let K := (ENNReal.ofReal (Canal.rate D) * pheat L (2*t) 0)^r
  have : IsFiniteMeasure (box L) := RareArms.isFiniteMeasure_cell L
  have : IsFiniteMeasure μ := by unfold μ;infer_instance
  have hk : K ≠ ∞ := ENNReal.pow_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pheat_ne_top hL (by positivity) _))
  let f (j : ℕ) (P : Vec Space r) (Q : Vec Space (r+p)) :=
    Harbor.charge L t R D O P Q * A j Q (Harbor.ends P Q ∘ τ)
  have hm (j) : Measurable (Function.uncurry (f j)) := by
    have he : Measurable (fun w : Vec Space r × Vec Space (r+p) => Harbor.ends w.1 w.2 ∘ τ) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply (τ i)).comp ends_meas
    exact (charge_meas L t R D O).mul (apply₂ (hA j) measurable_snd he)
  have hu' (j) (P) (Q) : f j P Q ≤ K*V :=
    mul_le_mul' (charge_bound hL ht R D O P Q) (hu j _ _)
  have hf : K * V ≠ ∞ := ENNReal.mul_ne_top hk hv
  exact twice_dct (ν:=Measure.pi fun _ => box L) (μ:=μ) (f:=f)
    (g:=fun P Q => Harbor.charge L t R D O P Q * B Q (Harbor.ends P Q ∘ τ)) hm hu' hf (fun P Q =>
    ENNReal.Tendsto.const_mul (hc Q (Harbor.ends P Q ∘ τ))
    (Or.inr ((charge_bound hL ht R D O P Q).trans_lt hk.lt_top).ne))

lemma pay_limit (hv : IsRepulsive v) (hL : 0 < L) (hb : 0 < b) (ht : 0 < t)
    (R D : ℝ) (O : Fin m → Space) (τ : Perm (Fin (r+p))) :
    Tendsto (fun j => pay (r:=r) (p:=p) L t R D O τ (wrap L (meshMap hv hL b (r+p) j)))
      atTop (𝓝 (pay (r:=r) (p:=p) L t R D O τ (wrap L (lifted v L b)))) := by
  refine pay_lim hL ht R D O τ (fun j => wrap_meas (mesh_meas hv hL b (r+p) j) L) ?_
    (ENNReal.pow_ne_top (n:=r+p) (pheat_ne_top hL hb 0))
    (wrap_lim hL hb (mesh_bound hv hL hb (r+p)) (limit_steps hv hL hb))
  exact fun j P Q => (ENNReal.tsum_le_tsum fun _ => mesh_bound hv hL hb _ j _ _).trans (wrap_free hL hb P Q)

end Bulk.Anchor
