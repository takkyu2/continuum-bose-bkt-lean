module

public import Bulk.FairwayKernel

/-! # Exact integration of the retained exterior mesh -/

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

lemma dest_meas (τ : Perm (Fin (1+p))) :
    Measurable (fun w : Vec Space 1 × Vec Space (1+p) =>
      Harbor.ends w.1 w.2 ∘ τ) :=
  measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).comp Anchor.ends_meas

lemma integrate (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (hW : Measurable (Function.uncurry W)) (e : Deck.Map (Fin n) (k+1) 1)
    (hn : n = 1*(k+1+1)+p) (σ : Perm (Back 1 p)) :
    let G := Inshore.gas hv hL hh j
    let π := Deck.join e hn σ
    (∫⁻ Y, Shore.dens G.M G.E π Y * lift G W π (Deck.first e 0) Y ∂Measure.pi fun _ => G.μ) ≤
      pay L (kernel L h W) (finSumFinEquiv.permCongr σ)
        (wrap L (Half.steps v L h (Kernel.cutoff hv hL) j)) := by
  intro G π
  let τ := (finSumFinEquiv : Back 1 p ≃ Fin (1+p)).permCongr σ
  let l := Kernel.cutoff hv hL
  have hm := (Shore.dens_meas G.links G.pair π).mul (lift_meas G hW π (Deck.first e 0))
  erw [Keel.decompose (Harbor.line e hn) hm,pay,
    ← Anchor.interchange hv.measurable hL hh l j
      (F:=bind (kernel L h W)) (G:=fun P Q => Harbor.ends P Q ∘ τ)
      (bind_meas (kernel_meas hW _ _) _) (dest_meas _)]
  refine lintegral_mono fun D => ?_
  refine le_trans (lintegral_mono fun X => stripped hv hL hh W e hn σ
    (Sum.elim X D ∘ (Harbor.line e hn).symm)) ?_
  have he (X : Front (k+1) 1 → Leg j) :
      Harbor.part e (Sum.elim X D ∘ (Harbor.line e hn).symm) = (fun i u => X (i,u)) := by
    funext i u
    change Sum.elim X D ((Harbor.line e hn).symm (Harbor.line e hn (.inl (i,u)))) = _
    rw [Equiv.symm_apply_apply];rfl
  have hw (X : Front (k+1) 1 → Leg j) :
      Harbor.rest e hn (Sum.elim X D ∘ (Harbor.line e hn).symm) = D := by
    funext i;simp [Harbor.rest]
  simp_rw [he,hw]
  have hprod := Canal.product (width k j) L (fun i => carry L h W (Harbor.dest D i))
    (fun i => carry_meas hW _ _ _) (Harbor.gas_meas L h l v D τ)
  simp only [Fin.prod_univ_one] at hprod
  exact hprod.le

def sumPay (L : ℝ) (p : ℕ) (K : Space → Space → ℝ≥0∞) (B : Inlet.Map (1+p)) :=
  (p ! : ℝ≥0∞)⁻¹ * ∑ τ, pay L K τ B

lemma pay_bound (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (hW : Measurable (Function.uncurry W)) (hn : n = 1*(k+1+1)+p) :
    let G := Inshore.gas hv hL hh j
    part G n (charge G W) ≤
      sumPay L p (kernel L h W) (wrap L (Half.steps v L h (Kernel.cutoff hv hL) j)) := by
  intro G
  let A := ∑ τ : Perm (Fin (1+p)), pay L (kernel L h W) τ
    (wrap L (Half.steps v L h (Kernel.cutoff hv hL) j))
  refine (reduce G hW hn).trans ?_
  refine le_trans (b:=(n ! : ℝ≥0∞)⁻¹ * ∑ _ : Deck.Map (Fin n) (k+1) 1, A) ?_ ?_
  · refine mul_le_mul_right (sum_le_sum fun e _ => ?_) _
    unfold A
    rw [← Equiv.sum_comp (finSumFinEquiv : Back 1 p ≃ Fin (1+p)).permCongr]
    exact sum_le_sum fun σ _ => integrate hv hL hh hW e hn σ
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  exact le_of_eq <| congrArg (· * A) (Keel.discount (n:=n) (m:=p) (Fin 1 × Fin (k+1+1))
    (by simpa using hn))

end Bulk.Fairway
